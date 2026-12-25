<svelte:options runes customElement={null} />

<script>
	import { getAllContexts, onDestroy, onMount } from 'svelte';

	onMount(() => { console.log('run 0.1#0'); return () => console.log('teardown 0.1#0'); });
	onDestroy(() => console.log('teardown 0.1#1'));
	console.log('keys 0.1#2' + ' ' + [...getAllContexts().keys()].join());
</script>


