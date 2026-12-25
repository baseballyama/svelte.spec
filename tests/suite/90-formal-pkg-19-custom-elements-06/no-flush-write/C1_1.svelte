<svelte:options runes customElement={null} />

<script>
	import { onDestroy } from 'svelte';

	$effect(() => { console.log('run 1.1#0'); return () => console.log('teardown 1.1#0'); });
	onDestroy(() => console.log('teardown 1.1#1'));
</script>


