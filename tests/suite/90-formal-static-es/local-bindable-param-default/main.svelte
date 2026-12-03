<script>
	let { a = $bindable() } = $props();
	function f(x = a) {
		return x;
	}
</script>
