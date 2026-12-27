<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { called, caught, get, map, pick, refs, rendered } from './run.js';
	import { vars } from './state.svelte.js';
	import { f20 as F20, f23 as F23, f26 as F26 } from './functions.svelte.js';
	import C25 from './C25.svelte';
	let { p } = $props();
	let o76 = $state.raw(pick(76, () => [F23, F23, F23, F23]));
	setContext('b', 25);
	setContext('b', 47);
	onDestroy(() => {
		called('onDestroy', 60);
		get(58, 'w5');
		get(59, 'b');
	});
	caught(67, () => rendered(67, render(F20, { props: { p: p + vars[0] }, context: map(67, []) })));
	get(68, 'w5');
	export function x() {
		return p;
	}
</script>

<o76.C p={vars[0]} /><C25 p={1} bind:this={refs[82]} /><F26 p={vars[0]} bind:this={refs[86]} />
