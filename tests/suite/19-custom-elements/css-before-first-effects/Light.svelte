<svelte:options customElement={{ tag: 'ce-t-css-first-effects-light', shadow: 'none' }} />

<script>
	let p;

	$effect(() => {
		console.log(`light ${getComputedStyle(p).color}`);
	});
</script>

<p class="light" bind:this={p}>light</p>

<style>
	.light {
		color: rgb(0, 0, 255);
	}
</style>
