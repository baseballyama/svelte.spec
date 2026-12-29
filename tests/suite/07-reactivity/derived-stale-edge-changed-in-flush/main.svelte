<script>
	let c = $state(true);
	let a = $state(1);
	let off = $state(false);
	let go = $state(0);
	const d = $derived(c ? a * 0 : 0);

	$effect(() => {
		if (off) c = false;
	});
	$effect(() => {
		if (go) a = go + 1;
	});

	function show(value) {
		console.log('block ' + value);
		return value;
	}
</script>

{#key show(d)}<p>{d}</p>{/key}
<button onclick={() => (off = true)}>off</button>
<button onclick={() => go++}>go</button>
