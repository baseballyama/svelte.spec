<svelte:options runes />
<script>
	import { fn, key } from '../lib.js';
</script>

<div {...{ [key(0)]: fn('f'), [key(1)]: "text", [key(2)]: undefined, "id": "a", "title": "t" }}></div><div {...{ [key(0)]: fn('f') }}></div><div title={"x"} {...{ [key(1)]: fn('f'), "title": "y" }} {...{ [key(1)]: fn('g'), [key(3)]: true, "lang": "en" }} class:c={1}></div><svelte:element this={"div"} {...{ [key(0)]: fn('f'), "class": ["a", { "b": 1, "c": 0 }] }}></svelte:element>
