<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts, setContext } from 'svelte';
	import { t, text } from './h.js';
	import C1 from './C1.svelte';

	let v0 = $state(getContext('m'));
	setContext('m', 'c&d');
	t('s1', (v0 = v0));
</script>

{#if 'c&d'}{@const v1 = text(getContext('l')) + text(getContext('k'))}<svelte:element this={undefined} title={getContext('k')}>{v1}</svelte:element><u>{(v0 = getContext('l'))}</u>{:else if getContext('k')}<C1 a={text(hasContext('m')) + text([...getAllContexts().keys()])} />{/if}
