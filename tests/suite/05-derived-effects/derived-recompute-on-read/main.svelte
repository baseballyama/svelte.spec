<script>
	let n = $state(1);
	let d = $derived.by(() => {
		console.log('compute');
		return n * 2;
	});

	function go() {
		console.log(d);
		n = 5;
		console.log('set');
		console.log(d);
		console.log(d);
	}
</script>

<button onclick={go}>go</button>
