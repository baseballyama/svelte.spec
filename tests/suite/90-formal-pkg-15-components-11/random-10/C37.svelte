<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 30);
	get(6, 'a');
	get(7, 'b');
	onDestroy(() => {
		called('onDestroy', 10);
		get(8, 'b');
		say(9, 0);
	});
	export function x() {
		return p + vars[1];
	}
</script>

{p + vars[0]};t11;{5};
