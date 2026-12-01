<script>
	let a = $state(1);
	let b = $state(10);

	async function sum() {
		return (await a) + b;
	}
</script>

<button onclick={() => b++}>b</button>

<p>{await sum()}</p>
