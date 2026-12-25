<svelte:options runes css="injected" />

<script>
	import { hydratable } from 'svelte';
	import { text } from './h.js';
	import C10 from './C10.svelte';

	let v0 = $state(text(text('b') + text('c&d')) + text('b'));
	let v1 = $state('b');
	let v2 = $state(v0);
	hydratable('j', () => 'v<\/script>');
</script>

<svelte:head><meta name={v1} />{#snippet s9(v3, v4)}<meta name={'b'} /><meta name={text('b') + text(v1)} /><meta name={text(v0) + text(v3)} />{/snippet}{@render s9(v2, v0)}<meta name={'x<y'} /></svelte:head><C10 a={v0} b={text(v2) + text(text(v0) + text(v0))} />

<style>
	:global(p) {
		--c2: 1;
	}
</style>
