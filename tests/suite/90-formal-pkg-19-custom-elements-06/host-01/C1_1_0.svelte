<svelte:options runes customElement={null} />

<script>
	import { onMount } from 'svelte';

	onMount(() => { console.log('run 1.1.0#0'); return () => console.log('teardown 1.1.0#0'); });
	onMount(() => { console.log('run 1.1.0#1'); return () => console.log('teardown 1.1.0#1'); });
</script>


