<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { render } from 'svelte/server';
	import { called, caught, get, map, pick, rendered } from './run.js';
	import { vars } from './state.svelte.js';
	import { f15 as F15 } from './functions.svelte.js';
	import C21 from './C21.svelte';
	let { p } = $props();
	let o82 = $state.raw(pick(82, () => [C21, C21, C21, C21]));
	$effect(() => {
		called('$effect', 42);
		get(41, 'b');
	});
	onDestroy(() => {
		called('onDestroy', 44);
		get(43, 'a');
	});
	get(45, 'b');
	caught(65, () => rendered(65, render(F15, { props: { p: 0 }, context: map(65, []) })));
</script>

<o82.C p={p + vars[0]} />
