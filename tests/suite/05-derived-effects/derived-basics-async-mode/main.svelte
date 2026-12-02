<script>
	let n = $state(1);
	let d = $derived.by(() => {
		console.log('compute');
		return n * 2;
	});
	let e = $derived(Math.floor(n / 2));
	$effect(() => {
		console.log('e', e);
	});
</script>

<button onclick={() => n++}>{d} {d}</button>
<button onclick={() => console.log('read', d)}>read</button>
