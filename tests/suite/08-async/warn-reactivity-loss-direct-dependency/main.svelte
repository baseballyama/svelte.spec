<script>
	let count = $state(0);

	async function delay(c) {
		if (c) {
			await new Promise((r) => setTimeout(r));
			count;
		}
		return c;
	}
</script>

<p>{await delay(count)}</p>
<button onclick={() => (count += 1)}>count++</button>
