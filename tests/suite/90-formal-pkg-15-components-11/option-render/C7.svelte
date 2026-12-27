<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C8 from './C8.svelte';
	get(22, 'k');
	get(23, 'given');
	all(24);
	setContext('k', 'own');
</script>

<C8 p={0} />
