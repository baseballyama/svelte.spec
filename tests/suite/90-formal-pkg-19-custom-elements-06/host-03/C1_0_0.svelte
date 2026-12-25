<svelte:options runes customElement={null} />

<script>
	import { onMount, setContext } from 'svelte';

	onMount(() => { console.log('run 1.0.0#0'); return () => console.log('teardown 1.0.0#0'); });
	setContext('j', 8);
</script>


