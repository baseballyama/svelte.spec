<svelte:options customRenderer="./renderer.js" />
<script>
	import Dom from './Dom.svelte';
	let items = $state(['a', 'b', 'c']);
	export function reverse() { items = items.toReversed(); }
	export function removeMiddle() { items = [items[0], items[2]]; }
</script>
<custom>{#each items as item (item)}<Dom message={item} />{/each}</custom>
