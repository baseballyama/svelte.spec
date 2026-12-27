<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C16 from './C16.svelte';
	get(31, 'k');
	get(32, 'given');
	all(33);
	setContext('k', 'own');
</script>

<C16 p={0} />
