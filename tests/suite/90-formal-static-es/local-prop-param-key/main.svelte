<script>
	let { a } = $props();
	function f({ [a]: b }) {
		return b;
	}
</script>
