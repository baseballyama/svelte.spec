<script>
	let count = $state(1);

	async function create() {
		const doubled = $derived(await Promise.resolve(count * 2));
		return doubled;
	}
</script>

<button onclick={() => create()}>create</button>
