<script>
	const bases = ['--x: [a;b]; color: blue; width: 1px', '--x: {a;b}; color: blue; width: 1px', "--x: 'a\\';b'; color: blue; width: 1px"];
</script>

{#each bases as base}
	<div style={base} style:color={'green'}></div>
{/each}
