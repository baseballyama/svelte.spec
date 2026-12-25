<svelte:options runes />

<script>
	import { hydratable } from 'svelte';
	import { text } from './h.js';
	import C1 from './C1.svelte';

	let v0 = $state(text('x<y') + text(text('a') + text('a')));
	hydratable('h', () => 'v<\/script>');
</script>

<C1 a={v0} />
