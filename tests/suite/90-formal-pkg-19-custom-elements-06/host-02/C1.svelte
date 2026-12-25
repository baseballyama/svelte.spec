<svelte:options runes customElement={null} />

<script>
	import { getAllContexts, onMount } from 'svelte';

	console.log('keys 1#0' + ' ' + [...getAllContexts().keys()].join());
	console.log('keys 1#1' + ' ' + [...getAllContexts().keys()].join());
	onMount(() => { console.log('run 1#2'); return () => console.log('teardown 1#2'); });
	console.log('keys 1#3' + ' ' + [...getAllContexts().keys()].join());
</script>


