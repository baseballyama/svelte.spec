<script>
	import Scene from './Scene.svelte';
	let items = $state(['x', 'y', 'z']);
	export function reverse() { items = items.toReversed(); }
</script>
{#each items as item (item)}<Scene n={item} />{/each}
