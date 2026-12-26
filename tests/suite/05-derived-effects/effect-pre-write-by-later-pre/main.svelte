<script>
	let n = $state(0);
	let m = $state(0);

	$effect.pre(() => {
		console.log(`pre ${m}`);
	});

	$effect.pre(() => {
		m = n;
	});

	$effect(() => {
		console.log(`user ${m}`);
	});

	function text(v) {
		console.log(`text ${v}`);
		return v;
	}
</script>

<p>{text(m)}</p>
<button onclick={() => n++}>x</button>
