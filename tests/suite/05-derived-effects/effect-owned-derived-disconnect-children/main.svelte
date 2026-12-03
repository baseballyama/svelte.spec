<script>
	let show = $state(true);
	let n = $state(0);
	const d = $derived.by(() => {
		$effect(() => {
			console.log('owned run');
			$effect(() => {
				console.log('child run');
				return () => console.log('child teardown');
			});
			return () => console.log('owned teardown');
		});
		return n;
	});
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}<p>{d}</p>{/if}
