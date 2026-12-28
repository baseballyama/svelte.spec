<script>
	let n = 1;
	const twice = (x) => x + x;
	function read(x) {
		return n + x;
	}
	function set(v) {
		n = v;
		n += 1;
	}
</script>

<button on:click={() => set(5)}>a</button>
<button on:click={() => (n = twice(n))}>b</button>
<p>{n}</p>
<p>{twice(n)}</p>
<p>{read(3)}</p>
