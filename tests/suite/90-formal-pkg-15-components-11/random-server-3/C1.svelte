<svelte:options runes />

<script>
	import { render } from 'svelte/server';
	import { caught, get, map, refs, rendered, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f10 as F10, f2 as F2 } from './functions.svelte.js';
	let { p } = $props();
	caught(23, () => rendered(23, render(F2, { props: { p: 2 }, context: map(23, [['b', 75]]) })));
	get(24, 'a');
	say(25, p + vars[0]);
	export function x() {
		return p;
	}
</script>

t26;<F10 p={vars[0]} bind:this={refs[61]} />
