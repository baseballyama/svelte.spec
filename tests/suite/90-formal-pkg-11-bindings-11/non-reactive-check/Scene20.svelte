<script>
	const o = { a: 'x', b: 'y' };
</script>

{#each [1] as _}<p bind:this={o.a}></p>{/each}
