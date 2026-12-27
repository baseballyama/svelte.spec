<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C10 from './C10.svelte';
	get(33, 'k');
	get(34, 'given');
	all(35);
	setContext('k', 'own');
</script>

<C10 p={0} />
