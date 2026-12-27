<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	import { f2 as F2 } from './functions.svelte.js';
	let { p } = $props();
	setContext('b', 81);
	setContext('b', 25);
	get(1, 'a');
	get(2, 'b');
	export function x() {
		return p;
	}
</script>

<div><F2 p={p + vars[1]} /></div>{p};
