<p>a</p>
<script>
	let x = 1;
</script>
<svelte:document></svelte:document>
{#if true}b{/if}<style>
	p {
		color: red;
	}
</style>
<svelte:body /><!-- c -->
<script module>
	let y = 1;
</script>
<svelte:window onresize={() => {}} />
text {1 + 1}
<svelte:options runes={true} />
<svelte:head><title>t</title></svelte:head>