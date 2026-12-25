<svelte:options runes />

<script>
	import { hydratable } from 'svelte';
	import { text } from './h.js';

	let { a: v0 = 'fa' } = $props();
	let v1 = $state(v0);
	hydratable('j', () => 'v<\/script>');
	let v2 = $state('x<y');
	let v3 = $state(text(v0) + text(v2));
</script>

<u>{v3}</u>
