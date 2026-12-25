<script>
	let { a: x = $bindable(evaluate(0, () => 'A')) } = $props();

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}
</script>
