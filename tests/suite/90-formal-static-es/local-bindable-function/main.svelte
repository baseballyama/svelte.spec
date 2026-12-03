<script>
	let { a = $bindable() } = $props();
	function f() {
		console.log(a);
	}
</script>
