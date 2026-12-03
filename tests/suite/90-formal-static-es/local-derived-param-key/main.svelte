<script>
	let a = $derived(1);
	function f({ [a]: b }) {
		return b;
	}
</script>
