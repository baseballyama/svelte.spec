<svelte:options runes />

<script>
	import { render } from 'svelte/server';
	import { caught, get, map, refs, rendered } from './run.js';
	import { vars } from './state.svelte.js';
	import { f8 as F8 } from './functions.svelte.js';
	import C6 from './C6.svelte';
	let { p } = $props();
	caught(16, () => rendered(16, render(C6, { props: { p: p + vars[0] }, context: map(16, [['a', 53]]) })));
	get(17, 'a');
	get(18, 'w10');
	get(19, 'w10');
	export function x() {
		return vars[0];
	}
</script>

<F8 p={2} bind:this={refs[22]} />
