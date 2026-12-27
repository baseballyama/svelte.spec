<svelte:options runes />

<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { called, get, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f3 as F3 } from './functions.svelte.js';
	let { p } = $props();
	setContext('a', 82);
	onMount(() => {
		called('onMount', 3);
		get(1, 'b');
		say(2, vars[0]);
	});
	get(4, 'b');
	onDestroy(() => {
		called('onDestroy', 6);
		get(5, 'a');
	});
	say(7, p + vars[1]);
	export function x() {
		return p;
	}
</script>

{p + vars[1]};t8;<F3 p={p} bind:this={refs[36]} />
