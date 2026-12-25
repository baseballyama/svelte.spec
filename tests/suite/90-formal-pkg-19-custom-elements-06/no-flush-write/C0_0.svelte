<svelte:options runes customElement={null} />

<script>

	$effect(() => { console.log('run 0.0#0'); return () => console.log('teardown 0.0#0'); });
	console.log('init 0.0#1');
</script>


