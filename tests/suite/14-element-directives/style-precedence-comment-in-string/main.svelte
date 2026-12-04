<script>
	const bases = ['--x: "/* a */"; width: 1px', '--u: url(a/*b*/c); width: 1px'];
</script>

{#each bases as base}
	<div style={base} style:color={'green'}></div>
{/each}
