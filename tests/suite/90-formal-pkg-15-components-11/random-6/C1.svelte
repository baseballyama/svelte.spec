<svelte:options runes />

<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f2 as F2 } from './functions.svelte.js';
	let { p } = $props();
	setContext('a', 83);
	onDestroy(() => {
		called('onDestroy', 3);
		get(1, 'a');
		get(2, 'a');
	});
	say(4, p + vars[1]);
	onMount(() => {
		called('onMount', 6);
		get(5, 'a');
	});
	onDestroy(() => {
		called('onDestroy', 9);
		get(7, 'b');
		get(8, 'a');
	});
	export function x() {
		return p;
	}
</script>

t10;t11;<F2 p={8} />
