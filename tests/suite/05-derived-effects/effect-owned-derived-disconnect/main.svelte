<script>
	let show = $state(true);
	let n = $state(0);
	let d = $derived.by(() => {
		console.log('evaluate');
		const v = n;
		$effect(() => {
			console.log('effect run ' + v);
			return () => console.log('teardown ' + v);
		});
		return v;
	});
</script>
<button onclick={() => (show = !show)}>toggle</button>
{#if show}<p>{d}</p>{/if}
