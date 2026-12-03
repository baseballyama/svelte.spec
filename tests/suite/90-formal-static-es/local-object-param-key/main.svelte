<script>
	let a = $state({ x: 1 });
	function f({ [a]: b }) {
		return b;
	}
</script>
