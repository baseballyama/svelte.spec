<script>
	let a = $state(0);
	let b = $state(1);
	let c = $state(null);
	let o = $state(null);

	function run() {
		console.log((a ||= 5), (b &&= 7), (c ??= 9));
		console.log((a ||= 6), (b &&= 0), (c ??= 10));
		const raw = { x: 1 };
		const v = (o ??= raw);
		console.log(v === raw, o === raw, o.x);
	}
</script>

<button onclick={run}>run</button>
<p>{a} {b} {c} {o?.x}</p>
