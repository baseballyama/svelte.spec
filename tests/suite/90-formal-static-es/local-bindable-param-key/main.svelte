<script>
	let { a = $bindable() } = $props();
	function f({ [a]: b }) {
		return b;
	}
</script>
