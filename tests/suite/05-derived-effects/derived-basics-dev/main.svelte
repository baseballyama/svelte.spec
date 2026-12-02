<script>
	let n = $state(1);
	let d = $derived.by(() => {
		console.log('compute');
		return n * 2;
	});
	let { x } = $derived({ x: n });
	$effect(() => {
		console.log('effect', x);
		return () => console.log('teardown', x);
	});
</script>

<button onclick={() => n++}>{d} {d}</button>
