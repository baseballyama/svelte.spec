<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#each [{ p: {}, b: 2 }] as { p: { a = b }, b }}<p>{a}|{b}</p>{/each}
