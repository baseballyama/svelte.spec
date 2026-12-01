<script>
	async function one() {
		return 1;
	}

	function two() {
		return new Promise((f) => setTimeout(() => f(2), 50));
	}

	let a = $derived(await one());
	let b = $derived(await two());
</script>

<p>{a} {b}</p>
