<svelte:options runes customElement={null} />

<script>
	import { onMount } from 'svelte';

	$effect(() => { console.log('run 1.1.0#0'); return () => console.log('teardown 1.1.0#0'); });
	$effect(() => { console.log('run 1.1.0#1'); return () => console.log('teardown 1.1.0#1'); });
	onMount(() => { console.log('run 1.1.0#2'); });
	$effect(() => { console.log('run 1.1.0#3'); return () => console.log('teardown 1.1.0#3'); });
</script>


