<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, pick } from './run.js';
	import { vars } from './state.svelte.js';
	import { f17 as F17, f19 as F19 } from './functions.svelte.js';
	let { p } = $props();
	let o23 = $state.raw(pick(23, () => [F19, F19, F19, F19]));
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

<div><F17 p={vars[0]} /></div><o23.C p={p} />
