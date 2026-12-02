<script>
	let n = 0;
	function inc() {
		n++;
	}
	$: console.log('n', n);
</script>

<button on:click={inc}>inc</button>
