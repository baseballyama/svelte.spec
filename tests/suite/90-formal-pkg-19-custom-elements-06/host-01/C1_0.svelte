<svelte:options runes customElement={null} />

<script>
	import { onDestroy, onMount } from 'svelte';

	onMount(() => { console.log('run 1.0#0'); });
	onMount(() => { console.log('run 1.0#1'); });
	onDestroy(() => console.log('teardown 1.0#2'));
	onMount(() => { console.log('run 1.0#3'); return () => console.log('teardown 1.0#3'); });
</script>


