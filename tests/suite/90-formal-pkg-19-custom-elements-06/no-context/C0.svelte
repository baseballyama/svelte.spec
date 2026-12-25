<svelte:options runes customElement={null} />

<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	import C0_0 from './C0_0.svelte';

	console.log('got 0#0' + ' ' + (getContext('k') ?? 'none'));
	console.log('got 0#1' + ' ' + (getContext('j') ?? 'none'));
	console.log('keys 0#2' + ' ' + [...getAllContexts().keys()].join());
	setContext('k', 3);
	console.log('had 0#4' + ' ' + hasContext('k'));
</script>

<C0_0 />
