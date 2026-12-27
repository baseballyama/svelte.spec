<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { caught, map, rendered } from './run.js';
	import { vars } from './state.svelte.js';
	import { f19 as F19, f21 as F21 } from './functions.svelte.js';
	let { p } = $props();
	setContext('b', 57);
	setContext('b', 22);
	caught(69, () => rendered(69, render(F19, { props: { p: p + vars[1] }, context: map(69, []) })));
	export function x() {
		return p;
	}
</script>

<div><F21 p={vars[1]} /></div>t78;
