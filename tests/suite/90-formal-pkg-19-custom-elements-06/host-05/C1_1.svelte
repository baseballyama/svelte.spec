<svelte:options runes customElement={null} />

<script>
	import { getAllContexts, onMount } from 'svelte';

	$effect(() => { console.log('run 1.1#0'); return () => console.log('teardown 1.1#0'); });
	console.log('keys 1.1#1' + ' ' + [...getAllContexts().keys()].join());
	onMount(() => { console.log('run 1.1#2'); return () => console.log('teardown 1.1#2'); });
	onMount(() => { console.log('run 1.1#3'); return () => console.log('teardown 1.1#3'); });
</script>


