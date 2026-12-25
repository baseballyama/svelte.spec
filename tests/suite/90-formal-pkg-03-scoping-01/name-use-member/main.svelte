<script>
	const o = { act: () => console.log('instance') };
</script>

{#each [{ act: () => console.log('inner') }] as o}<p use:o.act></p>{/each}
