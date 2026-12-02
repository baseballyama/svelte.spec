<script>
	let n = 0;
	function f() {
		$: console.log('labelled', n);
	}
	f();
</script>

<button on:click={() => { n++; f(); }}>inc</button>
