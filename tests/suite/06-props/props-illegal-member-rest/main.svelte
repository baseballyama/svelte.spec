<script>
	let { a, ...rest } = $props();

	function f() {
		return rest.$$slots;
	}
</script>
