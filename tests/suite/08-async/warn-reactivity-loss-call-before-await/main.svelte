<script>
	let b = $state(10);

	async function read() {
		await 1;
		return b;
	}
</script>

<button onclick={() => b++}>b</button>
<p>{(await read()) + (await Promise.resolve(1))}</p>
