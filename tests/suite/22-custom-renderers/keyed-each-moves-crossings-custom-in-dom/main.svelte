<script>
	import Child from './Child.svelte';
	import { reset } from './renderer.js';
	export const rstate = reset();
	let items = $state(['a', 'b', 'c']);
	export function reverse() { items = items.toReversed(); }
	export function removeMiddle() { items = [items[0], items[2]]; }
</script>
<div>{#each items as item (item)}<Child message={item} />{/each}</div>
