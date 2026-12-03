<script>
	let n = $state(0);
	async function load() {
		for await (const x of [1, 2]) n += x;
	}
</script>

<button onclick={load}>{n}</button>
