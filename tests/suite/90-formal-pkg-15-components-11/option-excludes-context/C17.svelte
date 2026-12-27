<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C18 from './C18.svelte';
	get(42, 'k');
	get(43, 'given');
	all(44);
	setContext('k', 'own');
</script>

<C18 p={0} />
