<svelte:options runes />

<script>
	import { getContext, hasContext, getAllContexts } from 'svelte';
	import { text } from './h.js';
</script>

<i>{getContext('k')}{getContext('own')}{text(text(hasContext('k')) + text(hasContext('own'))) + text(text(hasContext('none')) + text([...getAllContexts().keys()]))}</i>
