<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	import { f5 as F5 } from './functions.svelte.js';
	let { p } = $props();
	setContext('a', 12);
	setContext('w1', 56);
	onDestroy(() => {
		called('onDestroy', 4);
		get(2, 'w1');
		get(3, 'a');
	});
	export function x() {
		return 4;
	}
</script>

<F5 p={p + vars[0]} />
