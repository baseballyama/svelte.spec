<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, pick, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f21 as F21 } from './functions.svelte.js';
	let { p } = $props();
	let o89 = $state.raw(pick(89, () => [F21, F21, F21, F21]));
	setContext('a', 65);
	setContext('a', 0);
	onDestroy(() => {
		called('onDestroy', 68);
		say(67, p);
	});
</script>

<o89.C p={vars[0]} />
