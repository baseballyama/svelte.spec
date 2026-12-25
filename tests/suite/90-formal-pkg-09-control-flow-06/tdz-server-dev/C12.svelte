<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#each [{ a: 1 }] as { a, b = a }}<p>{a}|{b}</p>{/each}
