<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('w3', 50);
	setContext('a', 9);
	$effect(() => {
		called('$effect', 51);
		get(49, 'a');
		get(50, 'w3');
	});
	$effect(() => {
		called('$effect', 53);
		say(52, 3);
	});
	export function x() {
		return p + vars[1];
	}
</script>

t54;t55;
