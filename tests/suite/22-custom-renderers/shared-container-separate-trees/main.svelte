<script>
	import { mount, unmount } from 'svelte';
	import Scene from './Scene.svelte';
	import Detached from './Detached.svelte';
	import { shared } from './renderer2.js';
	let items = $state([]);
	export { shared };
	export function show() { items = ['a', 'b', 'c']; }
	export function reverse() { items = items.toReversed(); }
	/** mounts a keyed list of Scenes into a detached element: their host nodes are in another tree */
	export function mountDetached() {
		const instance = mount(Detached, { target: document.createElement('div') });
		return { reverse: instance.reverse, destroy: () => unmount(instance) };
	}
</script>
{#each items as item (item)}<Scene n={item} />{/each}
