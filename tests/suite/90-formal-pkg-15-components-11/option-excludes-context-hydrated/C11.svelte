<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C12 from './C12.svelte';
	get(11, 'k');
	get(12, 'given');
	all(13);
	setContext('k', 'own');
</script>

<C12 p={0} />
