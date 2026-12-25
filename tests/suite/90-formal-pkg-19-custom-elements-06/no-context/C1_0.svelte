<svelte:options runes customElement={null} />

<script>
	import { getAllContexts, getContext, hasContext } from 'svelte';

	console.log('had 1.0#0' + ' ' + hasContext('k'));
	console.log('got 1.0#1' + ' ' + (getContext('k') ?? 'none'));
	console.log('got 1.0#2' + ' ' + (getContext('j') ?? 'none'));
	console.log('keys 1.0#3' + ' ' + [...getAllContexts().keys()].join());
</script>


