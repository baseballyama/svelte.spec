<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	import C4 from './C4.svelte';
	let { p } = $props();
	setContext('a', 2);
	get(5, 'a');
	onDestroy(() => {
		called('onDestroy', 8);
		get(6, 'a');
		get(7, 'a');
	});
	export function x() {
		return p + vars[0];
	}
</script>

<div><C4 p={p} /></div>
