text {1 + 1}
<svelte:options runes={true} />
<svelte:body />
<p>a</p>
<script>
	let x = 1;
</script>
<svelte:document></svelte:document>{#if true}b{/if}<style>
	p {
		color: red;
	}
</style>
<svelte:window onresize={() => {}} />
<!-- c -->
<script module>
	let y = 1;
</script>
<svelte:head><title>t</title></svelte:head>