# The entry `bend --publish` walks from (ez.toml), so that the package holds
# the laws a proof outside it can import beside the library. main.bend does not
# import them: what only parses neither checks nor builds them.
import Base
import ./main.bend as _Ezjson
import ./src/facts/octets.bend as _Octets
