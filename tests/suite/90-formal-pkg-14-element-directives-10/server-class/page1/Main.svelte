<svelte:options runes />
<script>
	import { note } from '../lib.js';
</script>

<div class={"a b c"} class:b={false} class:c={true} class:d={true} class:e={false}></div><div class={"a a-b b-a a"} class:a={false}></div><div class:b={false} class={note('base', "a&b \"c\" <d> b")} class:x&y={1}></div><div class={"a"} class:a={false}></div><div class={null} class:a={true}></div><div class={undefined} class:a={false}></div><div class={["a", ["b", 0, { "c": 1, "d": 0 }], null]} class:a={false} class:d={true}></div><div class={12} class:a={true}></div><svelte:element this={"div"} class={"a b"} class:a={false}></svelte:element>
