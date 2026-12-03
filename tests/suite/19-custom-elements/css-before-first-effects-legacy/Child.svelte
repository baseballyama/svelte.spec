<svelte:options customElement="ce-t-css-first-effects-legacy" />

<script>
	import { onMount } from 'svelte';

	let p;

	onMount(() => {
		console.log(`mount ${p.getRootNode().querySelectorAll('style').length} ${getComputedStyle(p).color}`);
	});
</script>

<p bind:this={p}>legacy</p>

<style>
	p {
		color: rgb(0, 128, 0);
	}
</style>
