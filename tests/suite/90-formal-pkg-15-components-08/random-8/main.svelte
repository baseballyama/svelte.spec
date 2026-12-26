<svelte:options runes={true} />

<script>
	import { mount, unmount } from 'svelte';
	import { instances } from './page.js';
	import C0 from './C0.svelte';

	let target;
	const trees = [];
	const steps = [
		() => (trees[0] = mount(C0, { target, props: { at: '0', p0: 1 } })),
		() => {
			const x = instances.get('0');
			x.set[0](0);
			x.set[1](x.get[1]() + 1);
		},
		() => {
			const x = instances.get('0');
			x.set[1](1);
		},
		() => {
			const x = instances.get('0');
			x.set[2](0);
		},
		() => {
			const x = instances.get('0');
			x.set[1](0);
		},
		() => {
			const x = instances.get('0');
			x.set[2](0);
			x.set[2](x.get[2]() + 1);
		},
		() => {
			const x = instances.get('0');
			x.set[0](1);
			x.set[1](x.get[1]() + 1);
		},
		() => {
			const x = instances.get('0');
			x.set[1](0);
			x.set[1](x.get[1]() + 1);
		},
		() => unmount(trees[0], { outro: true })
	];
</script>

{#each steps as step}
	<button onclick={step}>step</button>
{/each}
<div bind:this={target}></div>
