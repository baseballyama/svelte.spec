<svelte:options runes={true} />
<p>a</p>
<svelte:document></svelte:document>
<script>
	let x = 1;
</script>
{#if true}b{/if}<svelte:window onresize={() => {}} /><style>
	p {
		color: red;
	}
</style>
<!-- c -->
<svelte:head><title>t</title></svelte:head>
<script module>
	let y = 1;
</script>
text {1 + 1}
<svelte:body />