<svelte:options runes />
<script>
	import { fn, key } from '../lib.js';
	import Child from './Child.svelte';
</script>

<Child {...{ [key(0)]: fn('f'), [key(3)]: "x", "id": "a" }} title={"b"}>{"c"}</Child>
