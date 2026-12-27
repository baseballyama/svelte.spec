<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C9 from './C9.svelte';
	get(31, 'k');
	get(32, 'given');
	all(33);
	setContext('k', 'own');
</script>

<C9 p={0} />
