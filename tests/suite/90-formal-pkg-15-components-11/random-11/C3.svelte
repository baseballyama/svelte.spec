<svelte:options runes />

<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { called, get, refs } from './run.js';
	import { f12 as F12, f4 as F4 } from './functions.svelte.js';
	import C8 from './C8.svelte';
	let { p } = $props();
	setContext('b', 89);
	setContext('w3', 52);
	get(4, 'w3');
	onMount(() => {
		called('onMount', 6);
		get(5, 'a');
	});
	onDestroy(() => {
		called('onDestroy', 9);
		get(7, 'a');
		get(8, 'b');
	});
	onDestroy(() => {
		called('onDestroy', 11);
		get(10, 'w3');
	});
	export function x() {
		return p;
	}
</script>

<F4 p={3} bind:this={refs[30]} /><div><C8 p={p} /></div><F12 p={p} />
