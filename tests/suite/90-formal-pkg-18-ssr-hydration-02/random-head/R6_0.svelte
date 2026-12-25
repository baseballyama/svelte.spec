<svelte:options runes />

<script>
	import { hydratable } from 'svelte';
	import { text } from './h.js';

	let v0 = $state(text(text('x<y') + text('a')) + text('c&d'));
	hydratable('j', () => 'v<\/script>');
</script>

<svelte:head>{#snippet s12(v1, v2)}<meta /><meta name={text(text(v2) + text(v2)) + text('b')} />{/snippet}{@render s12(v0, v0)}</svelte:head>{#key v0}{#await new Promise(() => {})}<u>{text('a') + text('b')}</u><u>{text(v0) + text('a')}</u>{:then v1}<u>{v1}</u><u>{v0}</u><u>{v0}</u>{/await}{/key}
