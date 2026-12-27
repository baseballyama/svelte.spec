<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C3 from './C3.svelte';
	get(1, 'k');
	get(2, 'given');
	all(3);
	setContext('k', 'own');
</script>

<C3 p={0} />
