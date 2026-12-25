<svelte:options runes customElement={null} />

<script>
	import { getAllContexts, setContext } from 'svelte';

	console.log('init 1.1.1#0');
	console.log('keys 1.1.1#1' + ' ' + [...getAllContexts().keys()].join());
	setContext('k', 4);
</script>


