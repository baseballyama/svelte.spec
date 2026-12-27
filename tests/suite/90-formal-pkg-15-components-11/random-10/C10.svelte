<svelte:options runes />

<script>
	import { hydrate, onDestroy, onMount, setContext } from 'svelte';
	import { called, get, host, map, opened, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f11 as F11, f13 as F13 } from './functions.svelte.js';
	import C15 from './C15.svelte';
	let { p } = $props();
	setContext('a', 0);
	setContext('a', 47);
	onMount(() => {
		called('onMount', 29);
		opened(28, hydrate(F11, { target: host(28, true), props: { p: 1 }, context: map(28, [['w22', 49], ['w22', 81]]) }));
	});
	say(30, p);
	onDestroy(() => {
		called('onDestroy', 32);
		get(31, 'a');
	});
	say(33, p);
	export function x() {
		return 5;
	}
</script>

t34;<div><F13 p={vars[0]} /></div><C15 p={vars[0]} bind:this={refs[42]} />
