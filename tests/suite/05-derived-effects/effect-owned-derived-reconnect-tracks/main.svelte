<script>
	let show = $state(true);
	let m = $state(0);
	const a = $derived.by(() => {
		$effect(() => {
			console.log('with teardown m=' + m);
			return () => console.log('teardown');
		});
		return 'a';
	});
	const b = $derived.by(() => {
		$effect(() => {
			console.log('without teardown m=' + m);
		});
		return 'b';
	});
</script>

<button onclick={() => (show = !show)}>toggle</button>
<button onclick={() => m++}>m</button>
{#if show}<p>{a}{b}</p>{/if}
