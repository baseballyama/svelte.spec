<script>
	const obj = { v: 1 };
	let n = $state(0);
	let d = $derived((n, obj));
	let e = $derived(n < 2 ? null : undefined);

	$effect(() => {
		console.log('d', d.v);
	});
	$effect(() => {
		console.log('e', e);
	});
</script>

<button onclick={() => n++}>inc</button>
