<script>
	let r = $state(0);
	async function load() {
		r = await Promise.resolve(1);
	}
</script>

<button onclick={load}>{r}</button>
