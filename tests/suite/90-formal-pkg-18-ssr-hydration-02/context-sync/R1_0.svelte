<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts, setContext } from 'svelte';
	import { t, text } from './h.js';
	import C9 from './C9.svelte';
	import C11 from './C11.svelte';
	import C13 from './C13.svelte';

	t('before', undefined);
	let v0 = $state(text(getContext('k')) + text(hasContext('own')));
	setContext('own', 'root');
	setContext('k', text(getContext('k')) + text('+'));
</script>

<svelte:head><meta content={getContext('k')} /></svelte:head>{getContext('k')}{getContext('own')}{text(text(hasContext('k')) + text(hasContext('own'))) + text(text(hasContext('none')) + text([...getAllContexts().keys()]))}{#each ['1', '2'] as v1}<C9 />{/each}{#snippet s10(v1)}<C11 />{/snippet}{@render s10('p')}<C13 />
