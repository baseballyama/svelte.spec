<script>
	let a = $state({ x: 1 });
	function r() {
		a = { x: 2 };
	}
	{
		console.log(a);
	}
</script>
