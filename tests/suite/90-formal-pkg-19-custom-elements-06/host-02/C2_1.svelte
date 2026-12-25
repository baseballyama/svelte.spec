<svelte:options runes customElement={null} />

<script>
	import { onMount } from 'svelte';

	console.log('init 2.1#0');
	onMount(() => { console.log('run 2.1#1'); return () => console.log('teardown 2.1#1'); });
	console.log('init 2.1#2');
</script>


