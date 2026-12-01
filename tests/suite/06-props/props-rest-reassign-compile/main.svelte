<script>
	let { a, ...rest } = $props();

	function f() {
		rest = { x: 1 };
	}
</script>
