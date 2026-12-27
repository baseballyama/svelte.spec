<script>
	const o = { a: 'x', b: 'y' };
</script>

{#await 1 then _}<p bind:this={o.a}></p>{/await}
