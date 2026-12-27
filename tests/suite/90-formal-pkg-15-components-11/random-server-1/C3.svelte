<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	import { f4 as F4 } from './functions.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	let { p } = $props();
	setContext('b', 3);
	setContext('a', 70);
	get(2, 'b');
</script>

<F4 p={p + vars[0]} /><div><C12 p={7} /></div><C13 p={p + vars[1]} />
