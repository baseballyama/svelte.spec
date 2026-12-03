<script>
	let props = $props();

	function read() {
		return props.x;
	}

	props = { x: 'new' };
	console.log(read());
</script>
