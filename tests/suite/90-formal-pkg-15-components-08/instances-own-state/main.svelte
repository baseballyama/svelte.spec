<svelte:options runes={true} />

<script>
	import { mount } from 'svelte';
	import { instances, read } from './page.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';

	let target;
	const trees = [];
	const steps = [
		() => (trees[0] = mount(C0, { target, props: { at: '0' } })),
		() => (trees[1] = mount(C1, { target, props: { at: '1', p0: 4 } })),
		() => {
			const x = instances.get('0.0');
			x.set[0](x.get[0]() + 1);
			x.set[1](8);
		},
		() => {
			const x = instances.get('0.1');
			read('0.1', 0, x.get[0]());
			read('0.1', 1, x.get[1]());
		},
		() => {
			const x = instances.get('0.2.0.0');
			x.set[0](x.get[0]() + 1);
			x.set[0](x.get[0]() + 1);
		},
		() => {
			const x = instances.get('1');
			read('1', 0, x.get[0]());
			read('1', 1, x.get[1]());
			x.set[1](x.get[1]() + 1);
		},
		() => {
			const x = instances.get('0');
			x.set[0](0);
		},
		() => {
			const x = instances.get('0');
			x.set[0](1);
		},
		() => {
			const x = instances.get('0.0');
			read('0.0', 0, x.get[0]());
			read('0.0', 1, x.get[1]());
		},
		() => {
			const x = instances.get('0.1');
			read('0.1', 0, x.get[0]());
			read('0.1', 1, x.get[1]());
		},
		() => {
			const x = instances.get('0.2.0.0');
			read('0.2.0.0', 0, x.get[0]());
			read('0.2.0.0', 1, x.get[1]());
		}
	];
</script>

{#each steps as step}
	<button onclick={step}>step</button>
{/each}
<div bind:this={target}></div>
