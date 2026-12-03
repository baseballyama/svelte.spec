<script>
	let show = $state(true);
	let n = $state(0);
	const d = $derived.by(() => {
		const v = n;
		console.log('evaluate ' + v);
		$effect(() => {
			console.log('owned run ' + v);
			return () => console.log('owned teardown ' + v);
		});
		return v;
	});
</script>

<button onclick={() => (show = !show)}>toggle</button>
<button onclick={() => n++}>n</button>
{#if show}<p>{d}</p>{/if}
