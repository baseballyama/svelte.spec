<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C11 from './C11.svelte';
	get(42, 'k');
	get(43, 'given');
	all(44);
	setContext('k', 'own');
</script>

<C11 p={0} />
