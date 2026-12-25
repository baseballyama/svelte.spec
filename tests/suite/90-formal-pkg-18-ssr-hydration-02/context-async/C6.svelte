<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts, setContext } from 'svelte';
	import { M, text } from './h.js';
	import C7 from './C7.svelte';

	setContext('own', 'middle');
	setContext('m', 'M');
</script>

<u>{getContext('k')}{getContext('own')}{text(text(hasContext('k')) + text(hasContext('own'))) + text(text(hasContext('none')) + text([...getAllContexts().keys()]))}</u><C7 />
