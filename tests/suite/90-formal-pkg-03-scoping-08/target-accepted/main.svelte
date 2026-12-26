<script>
	let a = 1, b, o = { p: [] };
	function f() {
		(a) = 1;
		f().x = 1;
		[a, , (o.a) = 2, ...o.p] = [];
		({ x: { y: [b] }, a = 1 } = o);
		(o.a)++;
		o[0] ??= 1;
		for ([a, o.a] of []);
		for (o.a in o);
	}
</script>

<button onclick={() => (((a)) += 1)}>{a}{b}</button><button onclick={f}>x</button>