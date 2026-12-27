<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { caught, map, pick, rendered } from './run.js';
	import { vars } from './state.svelte.js';
	import { f28 as F28, f33 as F33, f35 as F35 } from './functions.svelte.js';
	import C31 from './C31.svelte';
	let { p } = $props();
	let o108 = $state.raw(pick(108, () => [F33, F33, F33, F33]));
	setContext('a', 85);
	caught(95, () => rendered(95, render(F28, { props: { p: p }, context: map(95, [['w80', 61]]) })));
	export function x() {
		return vars[0];
	}
</script>

<div><C31 p={p + vars[1]} /></div><o108.C p={p + vars[1]} /><div><F35 p={1} /></div>
