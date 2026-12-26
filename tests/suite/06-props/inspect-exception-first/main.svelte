<script>
	let n = $state(0);

	function read() {
		if (n === 0) throw new Error('first');
		return n;
	}

	$inspect(read()).with((type, value) => console.log([type, value]));
</script>

<button onclick={() => n++}>a</button>
<button onclick={() => n++}>b</button>
