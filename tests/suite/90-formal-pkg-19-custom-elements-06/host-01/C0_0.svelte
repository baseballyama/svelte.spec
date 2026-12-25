<svelte:options runes customElement={null} />

<script>
	import { onDestroy, onMount } from 'svelte';

	onMount(() => { console.log('run 0.0#0'); return () => console.log('teardown 0.0#0'); });
	onDestroy(() => console.log('teardown 0.0#1'));
	$effect(() => { console.log('run 0.0#2'); });
	onMount(() => { console.log('run 0.0#3'); });
</script>


