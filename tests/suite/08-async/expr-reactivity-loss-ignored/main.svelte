<script>
	let a = $state(1);
	let b = $state(10);

	async function sum() {
		// svelte-ignore await_reactivity_loss
		const x = await a;
		return x + b;
	}
</script>

<button onclick={() => b++}>b</button>

<p>{await sum()}</p>
