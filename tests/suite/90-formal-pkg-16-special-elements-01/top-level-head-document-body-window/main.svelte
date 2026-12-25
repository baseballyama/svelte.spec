<script module>
	let y = 1;
</script>
text {1 + 1}
<svelte:head><title>t</title></svelte:head>
<svelte:options runes={true} />
<p>a</p>
<svelte:document></svelte:document><script>
	let x = 1;
</script>
{#if true}b{/if}<svelte:body />
<style>
	p {
		color: red;
	}
</style>
<!-- c -->
<svelte:window onresize={() => {}} />