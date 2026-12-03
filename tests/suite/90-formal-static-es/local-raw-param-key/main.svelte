<script>
	let a = $state.raw({ x: 1 });
	function f({ [a]: b }) {
		return b;
	}
</script>
