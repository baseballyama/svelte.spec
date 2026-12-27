<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get, pick, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f6 as F6 } from './functions.svelte.js';
	let { p } = $props();
	let o16 = $state.raw(pick(16, () => [F6, F6, F6, F6]));
	setContext('a', 31);
	setContext('w8', 30);
	onDestroy(() => {
		called('onDestroy', 11);
		say(9, 6);
		get(10, 'b');
	});
	say(12, p);
	get(13, 'w8');
</script>

<o16.C p={p + vars[0]} />
