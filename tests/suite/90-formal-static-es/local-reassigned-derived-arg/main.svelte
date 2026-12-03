<script>
	let a = $state({ x: 1 });
	function r() {
		a = { x: 2 };
	}
	const d = $derived(a);
</script>
