<script>
	const o = { a: 'x', b: 'y' };
</script>

{#key 1}<div><p bind:this={o.a}></p></div>{/key}
