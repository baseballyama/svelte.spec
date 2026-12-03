<script>
	let n = $state(0);
	const d = $derived(n > 0 ? -0 : 0);
	$effect(() => {
		console.log('effect ' + Object.is(d, -0));
	});
</script>

<button onclick={() => n++}>inc</button>
<button onclick={() => console.log('read ' + Object.is(d, -0))}>read</button>
