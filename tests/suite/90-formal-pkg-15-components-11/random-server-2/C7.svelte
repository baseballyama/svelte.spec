<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	say(19, 0);
	onDestroy(() => {
		called('onDestroy', 22);
		get(20, 'b');
		get(21, 'b');
	});
	$effect(() => {
		called('$effect', 24);
		say(23, vars[0]);
	});
	export function x() {
		return 2;
	}
</script>

{p + vars[1]};t25;
