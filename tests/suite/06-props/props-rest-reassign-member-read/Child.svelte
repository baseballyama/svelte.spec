<script>
	let { ...rest } = $props();

	function read() {
		return rest.x;
	}

	rest = { x: 'new' };
	console.log(read());
</script>
