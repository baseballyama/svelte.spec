<script>
	let { a, b = $bindable(), c, d = evaluate(() => '3') } = $props();

	function evaluate(f) {
		return f();
	}

	const results = [
		(() => a++)(),
		(() => a)(),
		(() => b--)(),
		(() => b)(),
		(() => ++b)(),
		(() => c++)(),
		(() => c)(),
		(() => --d)(),
		(() => d)(),
	];
</script>

<p>{results.map((value) => `${typeof value} ${value}`).join(', ')}</p>
