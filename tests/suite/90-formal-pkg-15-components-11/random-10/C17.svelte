<svelte:options runes />

<script>
	import { hydrate, onMount, setContext } from 'svelte';
	import { called, host, map, opened, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f18 as F18 } from './functions.svelte.js';
	import C20 from './C20.svelte';
	let { p } = $props();
	setContext('b', 16);
	onMount(() => {
		called('onMount', 59);
		opened(58, hydrate(F18, { target: host(58, true), props: { p: 0 }, context: map(58, [['a', 31], ['a', 42]]) }));
	});
	say(60, p);
	say(61, p);
</script>

<C20 p={p + vars[0]} />{p + vars[1]};
