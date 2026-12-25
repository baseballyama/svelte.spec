<script module>
	let a = { n: 0 };
	let b = 0;
	export function set(v) {
		a = v;
		b += 1;
	}
</script>

<script>
	let x, y;
	$: x = a.n + b;
	$: {
		const f = () => a;
		y = f();
	}
	$: b = 2;
	const z = b;
</script>

{x}{y}{z}{a}
