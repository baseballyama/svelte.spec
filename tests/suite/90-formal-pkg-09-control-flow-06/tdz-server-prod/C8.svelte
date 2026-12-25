<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#each [{ b: 2 }] as { a = n || b, b }}<p>{a}|{b}</p>{/each}
