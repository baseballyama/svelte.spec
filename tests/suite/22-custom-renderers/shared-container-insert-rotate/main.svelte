<script>
	import Scene from './Scene.svelte';
	import { shared } from './renderer2.js';
	let items = $state(['a', 'b', 'c']);
	export { shared };
	export function insert() { items = [items[0], 'x', ...items.slice(1)]; }
	export function rotate() { items = [items[items.length - 1], ...items.slice(0, -1)]; }
	export function remove() { items = items.filter((i) => i !== 'x'); }
	export function reverse() { items = items.toReversed(); }
</script>
{#each items as item (item)}<Scene n={item} />{/each}
