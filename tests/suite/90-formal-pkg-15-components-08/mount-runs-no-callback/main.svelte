<svelte:options runes={true} />

<script>
	import { mount, unmount } from 'svelte';
	import C0 from './C0.svelte';

	let target;
	const trees = [];
	const steps = [
		() => (trees[0] = mount(C0, { target, props: { at: '0' } })),
		() => unmount(trees[0])
	];
</script>

{#each steps as step}
	<button onclick={step}>step</button>
{/each}
<div bind:this={target}></div>
