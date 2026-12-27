<svelte:options runes />

<script>
	import { hydrate, onMount } from 'svelte';
	import { called, get, host, map, opened, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f13 as F13 } from './functions.svelte.js';
	import C9 from './C9.svelte';
	import C16 from './C16.svelte';
	let { p } = $props();
	onMount(() => {
		called('onMount', 38);
		opened(36, hydrate(C9, { target: host(36, true), props: { p: 4 }, context: map(36, [['b', 23], ['a', 41]]) }));
		get(37, 'b');
	});
	$effect(() => {
		called('$effect', 40);
		say(39, vars[1]);
	});
	say(41, p);
	onMount(() => {
		called('onMount', 51);
		opened(50, hydrate(F13, { target: host(50, true), props: { p: 7 } }));
	});
	export function x() {
		return p + vars[1];
	}
</script>

<div><C16 p={p} /></div>
