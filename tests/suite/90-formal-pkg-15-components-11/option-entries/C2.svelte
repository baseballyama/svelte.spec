<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { all, get } from './run.js';
	import C3 from './C3.svelte';
	get(8, 'b');
	get(9, 'd');
	setContext('a', 'child');
	all(10);
</script>

<C3 p={0} />
