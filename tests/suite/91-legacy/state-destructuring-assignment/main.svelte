<script>
	let a = 1;
	let b = 2;
	let c = 0;
	let rest = [];
	function swap() {
		[a, b] = [b, a];
	}
	function obj() {
		({ x: c, ...rest } = { x: 5, y: 6 });
	}
</script>

<button on:click={swap}>swap</button>
<button on:click={obj}>obj</button>
<p>{a} {b} {c} {JSON.stringify(rest)}</p>
