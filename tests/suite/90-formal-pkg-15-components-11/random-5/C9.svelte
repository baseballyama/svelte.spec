<svelte:options runes />

<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { called, get, pick, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f11 as F11 } from './functions.svelte.js';
	import C10 from './C10.svelte';
	let { p } = $props();
	let o27 = $state.raw(pick(27, () => [undefined, undefined, undefined, undefined]));
	setContext('b', 67);
	setContext('a', 34);
	onDestroy(() => {
		called('onDestroy', 21);
		get(20, 'b');
	});
	onMount(() => {
		called('onMount', 23);
		say(22, p + vars[0]);
	});
	onMount(() => {
		called('onMount', 26);
		get(24, 'a');
		get(25, 'a');
	});
</script>

<o27.C p={3} /><div><C10 p={vars[0]} /></div><F11 p={vars[1]} bind:this={refs[35]} />
