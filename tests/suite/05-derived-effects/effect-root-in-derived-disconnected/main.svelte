<script>
	let show = $state(true);
	let stop;
	let d = $derived.by(() => {
		stop = $effect.root(() => {
			$effect(() => {
				console.log('root effect');
				return () => console.log('root teardown');
			});
		});
		return 'd';
	});
</script>

<button onclick={() => (show = !show)}>toggle</button>
<button onclick={() => stop()}>stop</button>
{#if show}<p>{d}</p>{/if}
