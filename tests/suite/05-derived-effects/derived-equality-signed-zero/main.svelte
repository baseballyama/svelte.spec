<script>
	let n = $state(0);
	let d = $derived(n % 2 === 0 ? 0 : -0);
	let e = $derived.by(() => {
		console.log('read', Object.is(d, -0) ? '-0' : String(d));
		return d;
	});
	$effect(() => {
		e;
		console.log('effect');
	});
</script>

<button onclick={() => n++}>inc</button>
