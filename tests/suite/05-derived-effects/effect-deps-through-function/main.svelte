<script>
	let n = $state(0);
	function read() {
		return n;
	}
	$effect(() => {
		console.log(read());
	});
</script>

<button onclick={() => n++}>inc</button>
