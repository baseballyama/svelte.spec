<svelte:options runes />

<script>
	import { hydrate, mount, onDestroy, onMount } from 'svelte';
	import { called, get, host, map, opened, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f15 as F15, f17 as F17 } from './functions.svelte.js';
	import C14 from './C14.svelte';
	let { p } = $props();
	onDestroy(() => {
		called('onDestroy', 38);
		say(36, p + vars[1]);
		get(37, 'a');
	});
	onMount(() => {
		called('onMount', 59);
		opened(47, mount(C14, { target: host(47), props: { p: 5 }, context: map(47, [['a', 46], ['w35', 41]]) }));
		opened(58, hydrate(F15, { target: host(58, true), props: { p: 4 }, context: map(58, [['w35', 43]]) }));
	});
	get(60, 'b');
	export function x() {
		return p;
	}
</script>

<F17 p={vars[0]} />
