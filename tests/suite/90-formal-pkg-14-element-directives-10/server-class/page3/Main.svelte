<svelte:options runes />
<script>
	import { fn, note } from '../lib.js';
</script>

<div class:b={false} {...{ "class": "a b" }} title={"t"} {...{ "class": ["b", "c", { "d": 1 }] }} class:d={false}></div><div class={"a b"} {...{ "class": null }} class:c={true}></div><div class={"a b"} {...{ "class": undefined }} class:b={false}></div><div {...{ "class": "a b" }} class={note('last', ["x", "y"])} class:y={false}></div><div {...{ "class": "a" }} {...null} {...{ "id": "i" }} class:b={1}></div><div title={"gone"} {...{ "title": fn('f'), "class": "a" }} lang={fn('g')} class:b={1}></div><svelte:element this={"div"} class={"a"} {...{ "class": "b c" }} class:b={false}></svelte:element>
