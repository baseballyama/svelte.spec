<script>
	import Child from './Child.svelte';
	import Grandchild from './Grandchild.svelte';
	import renderer_a, { scene_a } from './renderer-a.js';
	import { scene_b } from './renderer-b.js';
	import { mount, unmount } from 'svelte';
	let items = $state.raw([]);
	export function start() { return mount(Grandchild, { target: scene_a, renderer: renderer_a, props: { item: 'x' } }); }
	export function show() { items = ['a', 'b']; }
	export function reverse() { items = items.toReversed(); }
	export { scene_b, unmount };
</script>
<output>{#each items as item (item)}<Child {item} />{/each}</output>
