<svelte:options runes={false} />

<script>
	import { hasContext } from 'svelte';
	import { run } from './run.js';
	import { f5 } from './helpers.svelte.js';
	import C9 from './C9.svelte';

	run(31, () => hasContext('c'));
	f5();
</script>

<C9 />
