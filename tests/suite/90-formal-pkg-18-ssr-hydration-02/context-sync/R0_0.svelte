<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts, setContext } from 'svelte';
	import { t, text } from './h.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';

	t('before', undefined);
	let v0 = $state(text(getContext('k')) + text(hasContext('own')));
	setContext('own', 'root');
	setContext('k', text(getContext('k')) + text('+'));
</script>

<svelte:head><meta content={getContext('k')} /></svelte:head>{getContext('k')}{getContext('own')}{text(text(hasContext('k')) + text(hasContext('own'))) + text(text(hasContext('none')) + text([...getAllContexts().keys()]))}{#each ['1', '2'] as v1}<C1 />{/each}{#snippet s2(v1)}<C3 />{/snippet}{@render s2('p')}<C5 />
