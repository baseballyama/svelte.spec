<script>
	let key = 'a';
	let obj = {};
	let other = {};
	function one() {
		console.log('one');
		return 1;
	}
	function two() {
		console.log('two');
		return 2;
	}
	$: obj[key] = one();
	$: other[String(key)] = two();
</script>

<button on:click={() => (key = 'b')}>{key}</button>
