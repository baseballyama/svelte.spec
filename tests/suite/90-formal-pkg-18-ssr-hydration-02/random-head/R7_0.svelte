<svelte:options runes css="injected" />

<script>
	import { hydratable } from 'svelte';
	import { text } from './h.js';

	let v0 = $state('a');
	hydratable('h', () => 'v<\/script>');
	let v1 = $state(text(v0) + text(text(v0) + text(v0)));
	let v2 = $state(v1);
	hydratable('h', () => 'v<\/script>');
</script>

<i {...{ title: 's', lang: 'en' }}>{'x<y'}</i>{@html '<s>h<\/s>'}

<style>
	:global(p) {
		--c1: 1;
	}
</style>
