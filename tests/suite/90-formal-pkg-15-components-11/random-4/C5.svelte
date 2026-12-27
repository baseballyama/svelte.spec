<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, pick, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f7 as F7 } from './functions.svelte.js';
	import C6 from './C6.svelte';
	let o20 = $state.raw(pick(20, () => [C6, C6, C6, C6]));
	setContext('b', 86);
	setContext('b', 43);
	say(11, vars[1]);
	$effect(() => {
		called('$effect', 13);
		say(12, vars[1]);
	});
</script>

t14;<o20.C p={vars[0]} /><F7 p={vars[1]} />
