<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C14 from './C14.svelte';
	get(22, 'k');
	get(23, 'given');
	all(24);
	setContext('k', 'own');
</script>

<C14 p={0} />
