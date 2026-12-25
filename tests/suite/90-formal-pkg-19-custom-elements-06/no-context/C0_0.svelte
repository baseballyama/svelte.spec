<svelte:options runes customElement={null} />

<script>
	import { getAllContexts, getContext } from 'svelte';

	console.log('got 0.0#0' + ' ' + (getContext('k') ?? 'none'));
	console.log('keys 0.0#1' + ' ' + [...getAllContexts().keys()].join());
</script>


