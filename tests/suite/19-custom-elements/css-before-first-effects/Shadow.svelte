<svelte:options customElement="ce-t-css-first-effects" />

<script>
	import { onMount } from 'svelte';

	let p;

	function check(label) {
		const root = $host().shadowRoot;
		console.log(`${label} ${root.querySelectorAll('style').length} ${getComputedStyle(p).color}`);
	}

	$effect(() => check('effect'));
	onMount(() => check('mount'));
</script>

<p bind:this={p}>shadow</p>

<style>
	p {
		color: rgb(0, 128, 0);
	}
</style>
