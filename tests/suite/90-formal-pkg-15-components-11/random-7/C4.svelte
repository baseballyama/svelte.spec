<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, pick } from './run.js';
	import { vars } from './state.svelte.js';
	import { f5 as F5, f7 as F7 } from './functions.svelte.js';
	let { p } = $props();
	let o23 = $state.raw(pick(23, () => [F7, F7, F7, F7]));
	setContext('w7', 13);
	setContext('w7', 89);
	get(8, 'b');
	onDestroy(() => {
		called('onDestroy', 11);
		get(9, 'w7');
		get(10, 'b');
	});
	export function x() {
		return vars[0];
	}
</script>

<div><F5 p={vars[0]} /></div><o23.C p={p} />
