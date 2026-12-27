<script>
	const o = { a: 'x', b: 'y' };
</script>

{#if true}<p bind:this={o.a}></p>{/if}
