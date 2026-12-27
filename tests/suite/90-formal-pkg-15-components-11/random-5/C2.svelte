<svelte:options runes />

<script>
	import { hydrate, onDestroy, setContext } from 'svelte';
	import { called, get, host, opened, refs, say } from './run.js';
	import { f7 as F7 } from './functions.svelte.js';
	import C3 from './C3.svelte';
	let { p } = $props();
	setContext('b', 49);
	$effect(() => {
		called('$effect', 14);
		opened(13, hydrate(C3, { target: host(13, true), props: { p: 2 } }));
	});
	say(15, p);
	onDestroy(() => {
		called('onDestroy', 17);
		get(16, 'b');
	});
	export function x() {
		return p;
	}
</script>

<F7 p={7} bind:this={refs[57]} />
