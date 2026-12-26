<svelte:options runes={true} />

<script>
	import { mount, unmount } from 'svelte';
	import { instances } from './page.js';
	import C0 from './C0.svelte';
	import C2 from './C2.svelte';

	let target;
	const trees = [];
	const steps = [
		() => (trees[0] = mount(C0, { target, props: { at: '0' } })),
		() => unmount(trees[0]),
		() => (trees[1] = mount(C2, { target, props: { at: '1' } })),
		() => {
			const x = instances.get('1');
			x.set[0](0);
		},
		() => unmount(trees[1]),
		() => unmount(trees[1])
	];
</script>

{#each steps as step}
	<button onclick={step}>step</button>
{/each}
<div bind:this={target}></div>
