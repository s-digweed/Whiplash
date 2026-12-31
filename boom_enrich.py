#!/usr/bin/env python3
"""Jpuffle5 Boomerang normalizer + CN Classic descriptions.

Two guides go through here:
  * "Jpuffle5 Boomerang.xml" - full treatment (titles, film years, descriptions)
  * "CNClassic.xml"          - descriptions only; titles stay exactly as the
                               calendar has them

Runs after boom.sh pushes the day's "Jpuffle5 Boomerang.xml" (see
.github/workflows/boom.yml). For every programme it:
  1. fixes the title (house style, typos, en-dash, stray spaces)
  2. films (slot >= 60 min, or a known film) get "Title (Year)"
  3. adds a <desc>: our own FIXED_DESC first, then OMDb (IMDb short plot),
     then TMDB, TVmaze, TVDB

Lookups are cached in boom_desc_cache.json (hits and misses, 60 days), so a
normal day costs only a handful of OMDb calls. Uses OMDB_API_KEY2 (its own
free key, separate from the Toonami enrichment's OMDB_API_KEY).
Pure stdlib apart from requests.
"""
import json, os, re, sys, time
import xml.etree.ElementTree as ET
from datetime import datetime

import requests

XML_FILE   = sys.argv[1] if len(sys.argv) > 1 else "Jpuffle5 Boomerang.xml"
CACHE_FILE = "boom_desc_cache.json"
TTL        = 60 * 86400
OMDB_KEY   = os.environ.get("OMDB_API_KEY2", "").strip()
TMDB_KEY   = os.environ.get("TMDB_API_KEY", "").strip()
TVDB_KEY   = os.environ.get("TVDB_API_KEY", "").strip()
BUDGET     = int(os.environ.get("BOOM_OMDB_BUDGET", "300"))

# ── 1. title fixes: Jpuffle5's name -> our name ─────────────────────────────
RENAME = {
    "Tom & Jerry": "Tom and Jerry",
    "Garfield & Friends": "Garfield and Friends",
    "Pixie & Dixie": "Pixie and Dixie and Mr. Jinks",
    "Pixie and Dixie": "Pixie and Dixie and Mr. Jinks",
    "Augie Doggie": "Augie Doggie and Doggie Daddy",
    "Huckleberry Hound": "The Huckleberry Hound Show",
    "The Banana Splits": "The Banana Splits Adventure Hour",
    "The Snorks": "Snorks",
    "Flintstone Frolics": "The Flintstone Comedy Show",
    "MGM": "MGM Cartoons",
    "Ed, Edd, n Eddy": "Ed, Edd n Eddy",
    "Bucky O' Hare and the Toad Wars!": "Bucky O'Hare and the Toad Wars!",
    "All Dogs Go To Heaven": "All Dogs Go to Heaven",
    "All Dogs Go To Heaven 2": "All Dogs Go to Heaven 2",
    "Rocky and Bullwinkle": "The Rocky and Bullwinkle Show",
    "Pink Panther": "The Pink Panther Show",
    "SIGN OFF": "Sign Off",
}

# ── 2. films: title -> release year (known ones; new films get OMDb's year) ──
FILM_YEAR = {
    "Ghostbusters": 1984, "Beetlejuice": 1988, "Casper": 1995, "Scooby-Doo": 2002,
    "Underdog": 2007, "Shrek": 2001, "Shrek 2": 2004, "Shrek Forever After": 2010,
    "Coraline": 2009, "Corpse Bride": 2005, "Monster House": 2006, "Nimona": 2023,
    "Hotel Transylvania": 2012, "Hotel Transylvania 2": 2015, "The LEGO Movie": 2014,
    "The Book of Life": 2014, "The Polar Express": 2004, "The Halloween Tree": 1993,
    "The Nightmare Before Christmas": 1993, "Cloudy with a Chance of Meatballs": 2009,
    "Diary of a Wimpy Kid": 2010, "All Dogs Go to Heaven": 1989, "All Dogs Go to Heaven 2": 1996,
    "Pirates of the Caribbean: Dead Man's Chest": 2006, "Charlie and the Chocolate Factory": 2005,
    "Willy Wonka and the Chocolate Factory": 1971,
    "Wallace & Gromit: The Curse of the Were-Rabbit": 2005,
    "Scooby-Doo Meets the Boo Brothers": 1987, "Scooby-Doo and the Ghoul School": 1988,
    "Scooby-Doo and the Reluctant Werewolf": 1988, "Scooby-Doo! in Arabian Nights": 1994,
    "Scooby-Doo and the Witch's Ghost": 1999, "Scooby-Doo and the Monster of Mexico": 2003,
    "The Flintstones: On the Rocks": 2001, "The Flintstones Meet Rockula and Frankenstone": 1979,
    "The Flintstones: Little Big League": 1978, "The Flintstones 25th Anniversary Celebration": 1986,
    "Alvin and the Chipmunks Meet Frankenstein": 1999, "Alvin and the Chipmunks Meet the Wolfman": 2000,
    "Scary Godmother: Halloween Spooktacular": 2003, "Scary Godmother: The Revenge of Jimmy": 2005,
    "Spookley the Square Pumpkin": 2004, "Dear Dracula": 2012, "A Monsterous Holiday": 2013,
    "Casper's Scare School": 2006, "Billy & Mandy: Wrath of the Spider Queen": 2007,
    "Underfist: Halloween Bash": 2008, "The Banana Splits in Hocus Pocus Park": 1972,
    "An American Tail: The Mystery of the Night Monster": 1999,
    "The Haunting Hour: Don't Think About It": 2007,
    "My Little Pony: Equestria Girls – Rainbow Rocks": 2014,
    "My Little Pony: Equestria Girls – Friendship Games": 2015,
    "It's the Great Pumpkin, Charlie Brown": 1966,
    "A Johnny Bravo Christmas": 2001,     # Johnny Bravo S03 E18, shown as a dated special
    "Bugs Bunny's Thanksgiving Diet": 1979,
}
# long slots that are series, not films
NOT_FILM = {"The New Scooby-Doo Movies", "Sign Off", "MGM", "MGM Cartoons"}
# blocks / filler: no lookup
NO_LOOKUP = {"Sign Off", "MGM", "MGM Cartoons"}
# lookup alias for OMDb/TMDB when the on-air name differs from IMDb's
LOOKUP = {
    "Tom and Jerry": "Tom and Jerry", "Looney Tunes": "Looney Tunes",
    "The Rocky and Bullwinkle Show": "Rocky and His Friends",
    "Pink Panther and Pals": "Pink Panther and Pals",
    "Dr. Seuss' The Cat in the Hat": "The Cat in the Hat",
    "The New Adventures of Flash Gordon": "Flash Gordon",
    "He-Man & She-Ra: A Christmas Special": "He-Man and She-Ra: A Christmas Special",
}
# Half-hour TV specials (and odd short series) aired in 30-min slots: the year steers the
# lookup to the right one, and is shown in the title: "A Garfield Christmas (1987)".
SPECIAL_YEAR = {
    "A Garfield Christmas": 1987, "Garfield's Thanksgiving": 1989,
    "A Charlie Brown Thanksgiving": 1973, "Dr. Seuss' The Cat in the Hat": 1971,
    "Dr. Seuss on the Loose": 1973, "Daisy-Head Mayzie": 1995,
    "The Grinch Grinches the Cat in the Hat": 1982, "Yogi's Ark Lark": 1972,
    "Yogi Bear's All Star Comedy Christmas Caper": 1982, "Merry Madagascar": 2009,
    "The Thanksgiving That Almost Wasn't": 1972, "Bugs Bunny's Thanksgiving Diet": 1979,
    "Casper's First Christmas": 1979, "He-Man & She-Ra: A Christmas Special": 1985,
    "A Flintstone Family Christmas": 1993, "12 Tiny Christmas Tales": 2001,
    "Cabbage Patch Kids' First Christmas": 1984, "Christmas Comes to Pac-Land": 1982,
    "The Smurfs Christmas Special": 1982, "'Tis the Season to Be Smurfy": 1987,
    "Scooby-Doo! Haunted Holidays": 2012, "The Town Santa Forgot": 1993,
    "Tom & Jerry: A Nutcracker Tale": 2007,
}
# series whose IMDb entry needs a year to find the right one (title shown without it)
SERIES_YEAR = {"The New Adventures of Flash Gordon": 1979, "Richie Rich": 1980}   # 1980 Hanna-Barbera, not the 2015 sitcom
EMPTY_RETRY = 0              # a lookup that found nothing is never reused: tried again on every run
# Our own descriptions - win over every lookup, and replace any existing <desc>.
# Same text is used on CCN (Whiplash generate.py FIXED_DESC).
_TJ = ("Tom the cat and Jerry the mouse are frenemies whose small squabbles spiral into "
       "traps, crashes and all-out cartoon mayhem. Sometimes they team up against a common "
       "enemy; other times one of them sides with the enemy against the other.")
_DL = ("Dexter, a boy-genius with a secret laboratory, constantly battles his sister Dee Dee, "
       "who always gains access despite his best efforts to keep her out, as well as his arch-rival "
       "and neighbor, Mandark.")
_JS = ("Meet George Jetson and his quirky family: wife Jane, son Elroy and daughter Judy. "
       "Living in the automated, push-button world of the future hasn't made life any easier "
       "for the harried husband and father, who gets into one comical misadventure after another!")
_QD = ("Quick Draw McGraw is a dimwitted, lanky horse who causes chaos across the Old West. If he can get "
       "his six-shooter out of its holster at all, he usually shoots the wrong man. His partner, a Mexican burro "
       "named Baba Looey, does his best to help. Also on the show: cartoons featuring Snooper and Blabber, and "
       "Augie Doggie and Doggie Daddy.")
FIXED_DESC = {
    # CN Classic: the 30-min slots are the US half-hour series (Taqi's text, show level)
    "OH! Super Milk Chan": "Milk Chan is a drooling, potty-mouthed baby who lives in an apartment with an "
                           "obsolete robot named Tetsuko, a slug named Hanage, and an uncontrollable pet named "
                           "Robodog, sent on missions by the President of Everything.",
    "Tom and Jerry": _TJ, "Tom & Jerry": _TJ,
    "Dexter's Laboratory": _DL, "Dexter's Lab": _DL,
    "The Jetsons": _JS,
    # Hanna-Barbera & friends (Jpuffle5) - Taqi's write-ups
    "Snagglepuss": "Despite being a pink mountain lion, Snagglepuss is a rather sophisticated "
                   "individual who merely seeks to better himself and his living situation.",
    "Wally Gator": "Wally Gator is a friendly anthropomorphic alligator with a happy-go-lucky attitude. "
                   "He is a permanent resident of a city zoo, but regularly escapes to experience some "
                   "freedom. No matter how much he struggles to fit in the society of the outside world, "
                   "Wally is always returned to captivity.",
    "Heathcliff and the Catillac Cats": "Heathcliff is a streetwise orange house cat with thin black "
                   "stripes. The Catillac Cats are a gang of alley cats run by Riff Raff. Together, they "
                   "prowl the streets of Westfinster and get in trouble.",
    "The Banana Splits Adventure Hour": "A pop group consisting of four anthropomorphic animals host a "
                   "variety of cartoons, songs, and skits.",
    "Snorks": "The Snorks are playful, multicolored underwater creatures that use their built-in "
              "snorkels to dart about and make music.",
    "The Flintstone Comedy Show": "Fred and Barney have new positions as police officers, Wilma and "
                   "Betty have jobs as newspaper reporters at The Bedrock Gazette with Captain Caveman. "
                   "Pebbles and Bamm-Bamm are teenagers and they solve mysteries with Dino in a similar "
                   "fashion to Scooby-Doo. The Flintstones have new neighbors named the Frankenstones, a "
                   "family reminiscent of the Munsters.",
    "The New Fred and Barney Show": "The lives of the modern stone age families Fred, Wilma, Barney and "
                   "Betty residing in Bedrock. They deal with prehistoric quirks like dinosaur lawnmowers, "
                   "mammoth showers and encounters with saber-toothed creatures in a humorous manner.",
    "The Kwicky Koala Show": "Kwicky can move very quickly, which means he essentially disappears "
                   "whenever Wilferd Wolf is close to catching him. George and Joey are two stupid circus "
                   "dogs, the Bungle Brothers. Crazy Claws is a wildcat that rips things to shreds, "
                   "particularly his would-be captors, such as trapper Rawhide Clyde. Dirty Dawg and his "
                   "sidekick Ratso are bums.",
    "MGM Cartoons": "A compilation of theatrical shorts that were produced by Metro-Goldwyn-Mayer "
                   "studios, spanning from the 1930s to the 1960s.",
    "Pixie and Dixie and Mr. Jinks": "Pixie and Dixie are two mice who have to deal with a Beatnik cat "
                   "\u2014 Mr. Jinks \u2014 who lives in the house as well. And boy, does he hate those "
                   "\"meeces to pieces\".",
    "The New Adventures of Speed Racer": "A new story arc of Speed Racer that involves time travel and "
                   "mutants from the future interfering in present-day affairs.",
    # Quick Draw McGraw family (also used on Boomerang Reborn) - Taqi's write-ups
    "Quick Draw McGraw": _QD,
    "The Quick Draw McGraw Show": _QD,
    "Augie Doggie and Doggie Daddy": "The domestic adventures of Doggie Daddy, a single-parent dog raising his "
                   "son, Augie Doggie. Augie sometimes gets his dear old dad in trouble, but the love between "
                   "father and son usually wins out.",
    # Boomerang Zoo: an old Boomerang block, not a show - nothing to look up
    "Boomerang Zoo": ("Step right up to the Boomerang Zoo, where the classic cartoon critters roam free: "
                      "bears, gorillas, gators, hippos and more from Hanna-Barbera's menagerie, all in one "
                      "wild hour.\n\nPlease don't feed the animals."),
    "Bugs Bunny's Thanksgiving Diet": ("Dr. Bugs Bunny, diet counselor, helps a parade of overstuffed Looney "
                                       "Tunes patients survive the holiday feast, with classic cartoons served "
                                       "up along the way."),
    "A Johnny Bravo Christmas": ("On Christmas Eve, Johnny realizes he forgot to mail his and Momma's wish "
                                 "lists to Santa. To make sure he gets all the \"free stuff\" he's been "
                                 "looking forward to, Johnny heads to the North Pole himself, has the holiday "
                                 "adventure of a lifetime and learns the true meaning of Christmas."),
    # Richie Rich: the 1980 Hanna-Barbera cartoon (lookups kept finding the 2015 sitcom)
    "Richie Rich": ("The world's richest boy uses his fortune, gadgets, and friends to stop criminals, "
                    "thwart his rival cousin, and go on global adventures."),
    # Top Cat (Jpuffle5, CN Classic, Boomerang Reborn) - Taqi's write-up
    "Top Cat": "Top Cat, known as T.C. to his friends, is the fast-talking, streetwise leader of an alley cat "
               "gang in New York City's Hoagy's Alley. Constantly chasing get-rich-quick schemes, he clashes "
               "with local beat cop Officer Charlie Dibble while relying on his loyal crew.",
    "Snooper and Blabber": "Snooper and Blabber are a cat-and-mouse detective duo. Super Snooper, the cat, is "
                   "more or less in charge whenever they take on a case, while Blabber Mouse follows whatever "
                   "orders Snooper gives him.",
}
# CN Classic: titles stay as the calendar has them, except these
CN_RENAME = {
    # misspellings
    "Pokemon": "Pokémon",
    "Kanakon": "Kanokon",
    "Prince of Tenni": "Prince of Tennis",
    "Fruits Baskets": "Fruits Basket",
    "The Marvelous Misadentures of Flapjack": "The Marvelous Misadventures of Flapjack",
    "Misadventures of Flapjack": "The Marvelous Misadventures of Flapjack",
    "My Hero Academia Vigilanties": "My Hero Academia: Vigilantes",
    "Scary God Mother": "Scary Godmother",
    "Looney Tune's Show": "The Looney Tunes Show",
    "Fosters Home for Imaginary Friends": "Foster's Home for Imaginary Friends",
    "Is It Wrong to Pickup Girls in a Dungeon?": "Is It Wrong to Try to Pick Up Girls in a Dungeon?",
    "Is It Wrong to Try to Pickup Girls in a Dungeon?": "Is It Wrong to Try to Pick Up Girls in a Dungeon?",
    "Thunder Cats": "ThunderCats",
    "Dragonball": "Dragon Ball",
    "Dragonball Z": "Dragon Ball Z",
    "Dexter's Lab": "Dexter's Laboratory",
    # one show, several spellings -> the official one
    "Ed, Edd, 'n Eddy": "Ed, Edd n Eddy",
    "Ed, Edd, and Eddy": "Ed, Edd n Eddy",
    "Courage The Cowardly Dog": "Courage the Cowardly Dog",
    "Courage the cowardly Dog": "Courage the Cowardly Dog",
    "Camp Lazlo!": "Camp Lazlo",
    "Battletech": "BattleTech",
    "Darling in the FRANXX": "DARLING in the FRANXX",
    "Darling in the Franxx": "DARLING in the FRANXX",
    "Gonna Be the Twin-Tail!": "Gonna Be the Twin-Tail!!",
    "Gonna be the Twin-Tail!": "Gonna Be the Twin-Tail!!",
    "Grim Adventures of Billy and Mandy": "The Grim Adventures of Billy & Mandy",
    "The Grim Adventures of Billy and Mandy": "The Grim Adventures of Billy & Mandy",
    "Harvey Birdman, Attorney At Law": "Harvey Birdman, Attorney at Law",
    "Hi Hi Puffy Ami Yumi": "Hi Hi Puffy AmiYumi",
    "Inuyasha": "InuYasha",
    "Kill La Kill": "Kill la Kill",
    "Kirby Right Back At Ya!": "Kirby: Right Back at Ya!",
    "MAD!": "MAD",
    "OK K.O.! Let's Be Heroes!": "OK K.O.! Let's Be Heroes",
    "Parasyte: The Maxim": "Parasyte -the maxim-",
    "Shin Chan": "Shin-chan",
    "Super Milk Chan!": "Super Milk-chan",
    "Super Milk-Chan": "Super Milk-chan",
    "Super-Milk Chan": "Super Milk-chan",
    "The PowerPuff Girls": "The Powerpuff Girls",
    "The Super Mario Bros. Super Show": "The Super Mario Bros. Super Show!",
    "Full Metal Panic": "Full Metal Panic!",
    "Zatch Bell": "Zatch Bell!",
    # capitalisation / punctuation of the official title
    "Attack On Titan": "Attack on Titan",
    "Lupin The Third": "Lupin III",                       # official name (Dec 2026)
    "Lupin the Third": "Lupin III",                       # (earlier runs' spelling, already in the file)
    "Lupin the Third Part 2": "Lupin the Third: Part II",
    "Lupin the Third Part II": "Lupin the Third: Part II",
    "Is this a Zombie?": "Is This a Zombie?",
    "Your Pretty Face is Going to Hell": "Your Pretty Face Is Going to Hell",
    "God, The Devil and Bob": "God, the Devil and Bob",
    "Pee-Wee's Playhouse": "Pee-wee's Playhouse",
    "Spider-man": "Spider-Man",
    "Swat Kats: The Radical Squadron": "SWAT Kats: The Radical Squadron",
    "Teen Titans Go": "Teen Titans Go!",
    "American Dad": "American Dad!",
    "Mucha Lucha": "¡Mucha Lucha!",
    "No Game, No Life": "No Game No Life",
    "High School of the Dead": "Highschool of the Dead",
    "Scooby-Doo, Where are You!?!": "Scooby-Doo, Where Are You!",
    "Don't Hug Me.  I'm Scared!": "Don't Hug Me I'm Scared",
    "I am Weasel": "I Am Weasel",
    "Cow and Chicken/I am Weasel": "Cow and Chicken / I Am Weasel",
    "2 Stupid Dogs/Super Secret Secret Squirrel": "2 Stupid Dogs / Super Secret Secret Squirrel",
    "KONOSUBA - God's blessing on this wonderful world!": "KonoSuba: God's Blessing on This Wonderful World!",
    "KONOSUBA – An Explosion on This Wonderful World!": "KonoSuba: An Explosion on This Wonderful World!",
}
YEAR_RE = re.compile(r"\s\((19|20)\d\d\)$")


def fix_title(t):
    t = re.sub(r"\s+", " ", (t or "")).strip()
    # "Equestria Girls - X" -> en dash like the official titles
    t = re.sub(r"(Equestria Girls) - ", r"\1 – ", t)
    return RENAME.get(t, t)


def minutes(p):
    f = lambda s: datetime.strptime(s[:14].ljust(14, "0"), "%Y%m%d%H%M%S")
    try:
        return (f(p.get("stop")) - f(p.get("start"))).total_seconds() / 60
    except Exception:
        return 0


# ── lookups ─────────────────────────────────────────────────────────────────
cache = {}
calls = {"omdb": 0, "tmdb": 0, "tvmaze": 0, "tvdb": 0}
left = BUDGET


def omdb(**q):
    global left
    if not OMDB_KEY or left <= 0:
        return None
    left -= 1; calls["omdb"] += 1
    try:
        j = requests.get("https://www.omdbapi.com/", params={"apikey": OMDB_KEY, **q}, timeout=20).json()
    except Exception:
        return None
    if "limit" in str(j.get("Error", "")).lower():
        left = 0; return None
    plot = (j.get("Plot") or "").rstrip()
    if q.get("plot") != "full" and plot.endswith(("...", "\u2026")) and j.get("imdbID"):
        f = omdb(i=j["imdbID"], plot="full") or {}           # IMDb cuts long short plots mid-word
        full = (f.get("Plot") or "").strip()
        j["Plot"] = full if full and full != "N/A" and not full.endswith(("...", "\u2026")) else "N/A"
    return j


def omdb_find(name, kind, year=None):
    """-> dict(plot, year, title) or {} if OMDb has nothing, None if not asked."""
    q = {"t": name, "type": kind, "plot": "short", **({"y": year} if year else {})}
    j = omdb(**q)
    if j is None:
        return None
    if j.get("Response") != "True":
        s = omdb(s=name, type=kind, **({"y": year} if year else {}))
        if s is None:
            return None
        hits = s.get("Search") or []
        j = (omdb(i=hits[0]["imdbID"], plot="short") or {}) if hits else {}
    plot = (j.get("Plot") or "").strip()
    return {"plot": "" if plot == "N/A" else plot, "year": (j.get("Year") or "")[:4],
            "title": j.get("Title", ""), "id": j.get("imdbID", "")}


def tmdb_plot(name, kind, year=None):
    if not TMDB_KEY:
        return ""
    calls["tmdb"] += 1
    path = "movie" if kind == "movie" else "tv"
    params = {"api_key": TMDB_KEY, "query": name}
    if year:
        params["year" if kind == "movie" else "first_air_date_year"] = year
    try:
        r = requests.get(f"https://api.themoviedb.org/3/search/{path}", params=params, timeout=20).json()
        res = r.get("results") or []
        return (res[0].get("overview") or "").strip() if res else ""
    except Exception:
        return ""


def tvmaze_plot(name):
    calls["tvmaze"] += 1
    try:
        r = requests.get("https://api.tvmaze.com/singlesearch/shows", params={"q": name}, timeout=20)
        if r.status_code != 200:
            return ""
        return re.sub(r"<[^>]+>", "", r.json().get("summary") or "").strip()
    except Exception:
        return ""


_tvdb_tok = None
def tvdb_plot(name):
    global _tvdb_tok
    if not TVDB_KEY or _tvdb_tok == "":
        return ""
    calls["tvdb"] += 1
    try:
        if _tvdb_tok is None:
            r = requests.post("https://api4.thetvdb.com/v4/login", json={"apikey": TVDB_KEY}, timeout=20)
            _tvdb_tok = (r.json().get("data") or {}).get("token") or ""
            if not _tvdb_tok:
                return ""
        r = requests.get("https://api4.thetvdb.com/v4/search", params={"query": name, "type": "series"},
                         headers={"Authorization": f"Bearer {_tvdb_tok}"}, timeout=20).json()
        for hit in r.get("data") or []:
            ov = (hit.get("overviews") or {}).get("eng") or hit.get("overview") or ""
            if ov.strip():
                return ov.strip()
    except Exception:
        pass
    return ""


def series_rest(name):
    """fallbacks after OMDb for a show: TMDB -> TVmaze -> TVDB"""
    return tmdb_plot(name, "tv") or tvmaze_plot(name) or tvdb_plot(name)


def _good(desc):
    """a cached description worth reusing: not blank, not cut off with '...'"""
    return bool(desc) and not desc.rstrip().endswith(("...", "\u2026"))


def special_plot(name, year=None):
    """A TV special is filed as a movie (or TV movie) on IMDb/TMDB, not a series."""
    for nm in dict.fromkeys([name, name.replace(" & ", " and ")]):
        if year:
            r = omdb_find(nm, "movie", year)
            if r is None: return ""
            if r.get("plot"): return r["plot"]
        j = omdb(t=nm, type="movie", plot="short")
        if j is None: return ""
        if j.get("Response") == "True" and norm(j.get("Title", "")) == norm(nm) \
                and j.get("Plot") not in (None, "N/A"):
            return j["Plot"].strip()
        d = tmdb_plot(nm, "movie", year)
        if d: return d
    return ""


def norm(s):
    return re.sub(r"[^a-z0-9]", "", s.lower())


def resolve(title, mins):
    """-> (display title, desc). Films are slots of 60+ min (Beetlejuice/Underdog/
    Scooby-Doo air both as a 30-min series and as a film)."""
    base = YEAR_RE.sub("", title)                       # already has (Year) from an earlier run
    if base in NO_LOOKUP or base in FIXED_DESC:         # our own text covers it - no lookup
        yr = FILM_YEAR.get(base)                        # dated specials keep their (Year)
        return (f"{base} ({yr})" if yr and base not in NO_LOOKUP else base), FIXED_DESC.get(base, "")
    if base in SPECIAL_YEAR:                            # a known special: special lookup FIRST
        key = f"special|{base}"                         # (a series search finds the wrong show,
        ent = cache.get(key)                            #  e.g. The Cat in the Hat Knows a Lot About That!)
        name, yr = LOOKUP.get(base, base), SPECIAL_YEAR[base]
        if ent and time.time() - ent.get("t", 0) < (TTL if _good(ent.get("desc")) else EMPTY_RETRY):
            return f"{base} ({yr})", ent["desc"]
        if ent and (not OMDB_KEY or left <= 0):
            return f"{base} ({yr})", ent["desc"]
        desc = special_plot(name, yr)
        if not desc:
            r = omdb_find(name, "series", yr)
            desc = (r or {}).get("plot", "")
        cache[key] = {"t": time.time(), "show": f"{base} ({yr})", "desc": desc}
        return f"{base} ({yr})", desc                   # specials carry their year, like films
    film = mins >= 60 and base not in NOT_FILM
    key = f"{'movie' if film else 'series'}|{base}"
    if not film and base in SERIES_YEAR:
        key += f"|{SERIES_YEAR[base]}"                  # year-pinned: don't reuse an older wrong match
    ent = cache.get(key)
    if ent and time.time() - ent.get("t", 0) < (TTL if _good(ent.get("desc")) else EMPTY_RETRY):
        return ent["show"], ent["desc"]
    if ent and (not OMDB_KEY or left <= 0):             # can't look up now: keep what we had (title year too)
        return ent["show"], ent["desc"]
    name, known = LOOKUP.get(base, base), FILM_YEAR.get(base)
    show, desc = base, ""
    if film:
        if known:                                       # known film: exact year, search allowed
            r = omdb_find(name, "movie", known)
            if r is None: return (f"{base} ({known})", "")      # out of budget: retry next run
            show, desc = f"{base} ({known})", r.get("plot", "")
        else:                                           # unknown long slot: exact title match only
            j = omdb(t=name, type="movie", plot="short")
            if j is None: return base, ""
            if j.get("Response") == "True" and norm(j.get("Title", "")) == norm(name):
                yr = (j.get("Year") or "")[:4]
                show = f"{base} ({yr})" if yr else base
                desc = "" if j.get("Plot") in (None, "N/A") else j["Plot"].strip()
                known = yr or None
            else:
                film = False                            # not a film after all -> series lookup
        if film and not desc:
            desc = tmdb_plot(name, "movie", known)
    if not film:
        yr = SERIES_YEAR.get(base)
        r = omdb_find(name, "series", yr)
        if r is None: return base, ""
        desc = r.get("plot", "") or series_rest(name) or special_plot(name, yr)
    if film and not desc:
        desc = special_plot(name, known)
    cache[key] = {"t": time.time(), "show": show, "desc": desc}
    return show, desc


def resolve_cn(title, mins):
    """CN Classic: title untouched, description only. Shows first (a 60-min slot
    there is usually two episodes), films only when OMDb has no show by that name."""
    key = f"cn|{title}"
    ent = cache.get(key)
    if ent and time.time() - ent.get("t", 0) < (TTL if _good(ent.get("desc")) else EMPTY_RETRY):
        return ent["desc"]
    if ent and (not OMDB_KEY or left <= 0):
        return ent["desc"]
    name = LOOKUP.get(title, YEAR_RE.sub("", title))
    name = {"Lupin III": "Lupin the Third", "Lupin the Third: Part II": "Lupin the Third Part II"}.get(name, name)
    r = omdb_find(name, "series")
    if r is None:
        return ""                                       # out of budget: retry next run
    desc = r.get("plot", "")
    if not desc and mins >= 80:                         # feature-length slot: try it as a film
        j = omdb(t=name, type="movie", plot="short")
        if j is None:
            return ""
        if j.get("Response") == "True" and norm(j.get("Title", "")) == norm(name):
            desc = "" if j.get("Plot") in (None, "N/A") else j["Plot"].strip()
        desc = desc or tmdb_plot(name, "movie")
    desc = desc or series_rest(name)
    cache[key] = {"t": time.time(), "desc": desc}
    return desc


# ── Animax NA (animax_na.xml): official English titles + descriptions ──────────
AX_RENAME = {
    "Beyblade: Metal Fusion": "Beyblade: Metal Saga",      # Dec 2026: Taqi keeps the chart's umbrella name
    "Voltron (1984)": "Voltron: Defender of the Universe (1984)",
    "Speed Racer": "Speed Racer (1967)",
    "Welcome to the N.H.K.!": "Welcome to the N.H.K.",
    "Bakugan: Battle Brawlers": "Bakugan Battle Brawlers",
    "Kimba The White Lion": "Kimba the White Lion",
    "Lupin The 3rd": "Lupin the 3rd",
    "Lupin The 3rd: The Castle of Cagliostro (1979)": "Lupin III: The Castle of Cagliostro (1979)",
    "Lupin the 3rd: The Castle of Cagliostro (1979)": "Lupin III: The Castle of Cagliostro (1979)",
    "Popee The Performer": "Popee the Performer",
    "Pokemon: DP": "Pokémon: Diamond and Pearl",
    "Gundam Wing": "Mobile Suit Gundam Wing",
    "Frieren": "Frieren: Beyond Journey's End",
    "Jojo's Bizarre Adventure": "JoJo's Bizarre Adventure",
    "Jojo's Bizarre Adventure (1993/2000 OVA)": "JoJo's Bizarre Adventure (1993/2000 OVA)",
    "Re:ZERO": "Re:ZERO -Starting Life in Another World-",
    "86: Eighty Six": "86 EIGHTY-SIX",
    "Ranma 1/2 (2024)": "Ranma ½ (2024)",
    "Cowboy Bebop: The Movie - Knockin' on Heaven's Door (2001)": "Cowboy Bebop: The Movie (2001)",
}
# name to look up when it differs from the on-air title
AX_LOOKUP = {
    "Re:ZERO -Starting Life in Another World-": "Re:Zero - Starting Life in Another World",
    "86 EIGHTY-SIX": "86: Eighty Six",
    "Pokémon: Diamond and Pearl": "Pokémon: Diamond and Pearl",
    "Hare+Guu": "Jungle wa Itsumo Hare nochi Guu",
    "Ninja Warrior (G4)": "Sasuke",
    "Shin-chan (Funimation)": "Crayon Shin-chan",
    "Super Milk-chan (Vintage Shorts)": "Super Milk-chan",
    "Laid-Back Camp (S1)": "Laid-Back Camp",
    "The Ghost in the Shell (2026) [Sneak Preview]": "The Ghost in the Shell (2026)",
    "Spy × Family Code: White (2023)": "Spy x Family Code: White (2023)",
}

def resolve_ax(title, mins):
    """Animax: description only. '(YYYY)' pins the year; a film is 80+ min with a year."""
    key = f"ax|{title}"
    ent = cache.get(key)
    if ent and time.time() - ent.get("t", 0) < (TTL if _good(ent.get("desc")) else EMPTY_RETRY):
        return ent["desc"]
    if ent and (not OMDB_KEY or left <= 0):
        return ent["desc"]
    look = AX_LOOKUP.get(title, title)
    ym = re.search(r"\((19|20)\d\d\)", look)
    year = ym.group(0)[1:-1] if ym else None
    name = re.sub(r"\s*[\(\[][^\)\]]*[\)\]]", "", look).strip()     # drop (1963) / (S1) / [Sneak Preview]
    # a film = feature-length AND carries its year; long slots without one are marathons
    film = bool(year) and mins >= 80
    kinds = ("movie", "series") if film else ("series", "movie")
    desc = ""
    for kind in kinds:
        r = omdb_find(name, kind, year)
        if r is None:
            return ""                                   # out of budget: retry next run
        desc = r.get("plot", "")
        if desc:
            break
    if not desc:
        desc = tmdb_plot(name, "movie" if film else "tv", year) or series_rest(name)
    cache[key] = {"t": time.time(), "desc": desc}
    return desc


# slips in looked-up text, fixed on the way out
DESC_FIX = {"Alex, Marty, Gloria, Melvin": "Alex, Marty, Gloria, Melman", "Alvin trys": "Alvin tries",
            "Simon trys": "Simon tries"}


def set_desc(p, te, desc, force=False):
    for _bad, _good in DESC_FIX.items():
        desc = desc.replace(_bad, _good)
    de = p.find("desc")
    if de is not None and not force:
        return
    if de is None:
        de = ET.Element("desc", {"lang": "en"})
        de.tail = te.tail
        p.insert(list(p).index(te) + 1, de)            # title, desc, icon - XMLTV order
    de.text = desc


def main():
    global cache
    try:
        cache = json.load(open(CACHE_FILE, encoding="utf-8"))
    except Exception:
        cache = {}
    tree = ET.parse(XML_FILE)
    root = tree.getroot()
    cn = root.find("channel[@id='CNClassic']") is not None
    ax = root.find("channel[@id='animax-na']") is not None
    if not (cn or ax) and root.find("channel[@id='Jpuffle5']") is None:
        sys.exit("not the Jpuffle5, CN Classic or Animax guide - skipped")
    n = renamed = films = descs = 0
    for p in root.iter("programme"):
        te = p.find("title")
        if te is None or not (te.text or "").strip():
            continue
        n += 1
        if ax:                                          # Animax: official titles + descriptions
            t = te.text.strip()
            if t in AX_RENAME:
                t = te.text = AX_RENAME[t]; renamed += 1
            if t in FIXED_DESC:
                set_desc(p, te, FIXED_DESC[t], force=True)
            elif p.find("desc") is None:
                d = resolve_ax(t, minutes(p))
                if d: set_desc(p, te, d)
        elif cn:                                        # CN Classic: description only
            t = te.text.strip()
            if t in CN_RENAME:
                t = te.text = CN_RENAME[t]; renamed += 1
            if t in ("Super Milk-chan", "Super Milk Chan", "OH! Super Milk Chan"):
                # 15+ min = the US half-hour series, shorter = the 1998 shorts (same rule as Toon Diggity)
                new = "OH! Super Milk Chan" if minutes(p) >= 15 else "Super Milk Chan"
                if new != t:
                    t = te.text = new; renamed += 1
            if t in FIXED_DESC:
                set_desc(p, te, FIXED_DESC[t], force=True)
            elif p.find("desc") is None:
                d = resolve_cn(t, minutes(p))
                if d: set_desc(p, te, d)
        else:
            old = te.text
            t = fix_title(old)
            show, desc = resolve(t, minutes(p))
            if show != old:
                te.text = show; renamed += 1
            if YEAR_RE.search(show):
                films += 1
            base = YEAR_RE.sub("", show)
            if base in FIXED_DESC:
                set_desc(p, te, FIXED_DESC[base], force=True)
            elif desc:
                set_desc(p, te, desc, force=True)       # the file keeps earlier runs' text: newer lookup wins
        de = p.find("desc")
        if de is not None and de.text:                  # slips fixed in text already in the file too
            for _bad, _good in DESC_FIX.items():
                de.text = de.text.replace(_bad, _good)
        if p.find("desc") is not None:
            descs += 1
    if not (cn or ax):
        ET.indent(tree, space="  ")                     # CN Classic / Animax keep their one-line layout
    tree.write(XML_FILE, encoding="UTF-8", xml_declaration=True)
    json.dump(cache, open(CACHE_FILE, "w", encoding="utf-8"), ensure_ascii=False, indent=1, sort_keys=True)
    label = "Animax NA" if ax else "CN Classic" if cn else "Jpuffle5"
    extra = f" · {renamed} titles fixed" + ("" if (cn or ax) else f" · {films} films with (Year)")
    print(f"{label}: {n} programmes{extra} · {descs} with descriptions · OMDb calls {calls['omdb']}"
          f"{'' if OMDB_KEY else ' (no OMDB_API_KEY2 secret)'} · TMDB {calls['tmdb']} · "
          f"TVmaze {calls['tvmaze']} · TVDB {calls['tvdb']}")


if __name__ == "__main__":
    main()
