<script>
	let z = 0;
	function f() {
		z = -0;
		console.log(1 / z);
	}
</script>

<button on:click={f}>{1 / z}</button>
