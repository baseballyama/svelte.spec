<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#each [{ b: 2 }] as { a = true ? 1 : b, b }}<p>{a}|{b}</p>{/each}
