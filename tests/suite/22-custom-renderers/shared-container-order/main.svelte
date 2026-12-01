<script>
	import Scene from './Scene.svelte';
	import { shared } from './renderer2.js';
	let items = $state([1, 2, 3]);
	let first = $state(false);
	export { shared };
	export function showFirst() { first = true; }
	export function reorder() { items = [3, 1, 2]; }
	export function remove() { items = [2]; first = false; }
	$effect.pre(() => { items; first; });
	$effect(() => { items; first; console.log(serialize()); });
	function serialize() {
		const out = [];
		const walk = (n) => { if (n.type === 'text') out.push(n.data); for (const c of n.children ?? []) walk(c); };
		walk(shared);
		return out.join(',');
	}
</script>
{#if first}<Scene n={0} />{/if}
{#each items as item (item)}<Scene n={item} />{/each}
