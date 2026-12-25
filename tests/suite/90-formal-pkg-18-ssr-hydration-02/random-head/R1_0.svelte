<svelte:options runes css="injected" />

<script>
	import { hydratable } from 'svelte';
	import { text } from './h.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';

	let v0 = $state('x<y');
	let v1 = $state(text(v0) + text(v0));
	hydratable('h', () => 'v<\/script>');
	let v2 = $state(v1);
</script>

<svelte:head>{#each ['p'] as v3}<meta name={v3} /><meta name={text(v3) + text('x<y')} />{/each}<meta /><C3 a={v2} b={text('x<y') + text(v1)} /></svelte:head>{@html '<s>h<\/s>'}<C4 a={v1} /><svelte:element this={undefined} {...{ title: 's', lang: 'en' }}>{v1}</svelte:element>

<style>
	:global(p) {
		--c1: 1;
	}
</style>
