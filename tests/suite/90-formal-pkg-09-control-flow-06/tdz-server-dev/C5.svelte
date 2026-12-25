<script>
	const J = (v) => JSON.stringify(v);
	const n = 0;
</script>

{#each [[undefined, 1]] as [a = b, b]}<p>{a}|{b}</p>{/each}
