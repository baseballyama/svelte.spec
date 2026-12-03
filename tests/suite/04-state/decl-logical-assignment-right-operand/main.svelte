<script>
	let n = 0;
	let a = $state(1);
	let b = $state(0);
	let c = $state('x');

	function run() {
		a ||= (n++, 2);
		b &&= (n++, 3);
		c ??= (n++, 4);
		const short = n;
		a &&= (n++, 5);
		b ||= (n++, 6);
		console.log(short, n, a, b, c);
	}
</script>

<button onclick={run}>run</button>
<p>{a} {b} {c}</p>
