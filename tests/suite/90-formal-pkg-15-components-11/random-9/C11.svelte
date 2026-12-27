<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f12 as F12 } from './functions.svelte.js';
	let { p } = $props();
	setContext('a', 68);
	setContext('a', 88);
	$effect(() => {
		called('$effect', 30);
		say(29, 4);
	});
	$effect(() => {
		called('$effect', 32);
		say(31, vars[1]);
	});
	get(33, 'a');
	say(34, p);
</script>

<F12 p={p + vars[1]} />
