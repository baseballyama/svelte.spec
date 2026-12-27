<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C14 from './C14.svelte';
	get(53, 'k');
	get(54, 'given');
	all(55);
	setContext('k', 'own');
</script>

<C14 p={0} />
