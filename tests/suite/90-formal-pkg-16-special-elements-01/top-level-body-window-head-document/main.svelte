<script module>
	let y = 1;
</script>
text {1 + 1}
<svelte:body />
<svelte:options runes={true} />
<p>a</p>
<svelte:window onresize={() => {}} /><script>
	let x = 1;
</script>
{#if true}b{/if}<svelte:head><title>t</title></svelte:head>
<style>
	p {
		color: red;
	}
</style>
<!-- c -->
<svelte:document></svelte:document>