<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#each [{}] as { a = b, b = 1 }}<p>{a}|{b}</p>{/each}
