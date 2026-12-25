<script>
	let { a = $bindable(evaluate(0, () => 'A')) } = $props();

	function evaluate(k, f) {
		console.log({ fallback: k });
		return f();
	}
</script>
