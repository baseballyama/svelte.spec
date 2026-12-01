<script>
	let n = $state(1);
	let d = $derived.by(() => {
		console.log('compute');
		return n * 2;
	});

	function go() {
		n = 5;
		console.log('set');
	}
</script>

<button onclick={go}>go</button>
<output>{d}</output>
