<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, pick, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f9 as F9 } from './functions.svelte.js';
	let { p } = $props();
	let o30 = $state.raw(pick(30, () => [F9, F9, F9, F9]));
	setContext('a', 62);
	setContext('a', 18);
	say(18, p + vars[1]);
	$effect(() => {
		called('$effect', 20);
		say(19, 3);
	});
	get(21, 'a');
</script>

t22;t23;<o30.C p={5} />
