<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C7 from './C7.svelte';
	get(21, 'k');
	get(22, 'given');
	all(23);
	setContext('k', 'own');
</script>

<C7 p={0} />
