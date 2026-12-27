<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, pick, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f4 as F4 } from './functions.svelte.js';
	import C8 from './C8.svelte';
	let { p } = $props();
	let o31 = $state.raw(pick(31, () => [C8, C8, C8, C8]));
	setContext('b', 56);
	onDestroy(() => {
		called('onDestroy', 7);
		say(6, vars[1]);
	});
</script>

<div><F4 p={p} /></div><o31.C p={p + vars[0]} />
