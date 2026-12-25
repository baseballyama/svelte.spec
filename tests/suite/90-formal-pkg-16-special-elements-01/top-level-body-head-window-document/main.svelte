<p>a</p>
<script>
	let x = 1;
</script>
<svelte:body />
{#if true}b{/if}<style>
	p {
		color: red;
	}
</style>
<svelte:head><title>t</title></svelte:head><!-- c -->
<script module>
	let y = 1;
</script>
<svelte:window onresize={() => {}} />
text {1 + 1}
<svelte:options runes={true} />
<svelte:document></svelte:document>