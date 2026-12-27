<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('w12', 36);
	setContext('b', 89);
	$effect(() => {
		called('$effect', 26);
		say(24, p + vars[0]);
		get(25, 'w3');
	});
</script>

t27;t28;
