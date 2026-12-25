<svelte:options runes customElement={null} />

<script>

	$effect(() => { console.log('run 1.0#0'); return () => console.log('teardown 1.0#0'); });
	$effect(() => { console.log('run 1.0#1'); });
	console.log('init 1.0#2');
</script>


