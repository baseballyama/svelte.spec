<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { fail } from './h.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';

	onDestroy(() => {
		fail('callback of the root');
	});
</script>

<C3 /><C4 />
