<svelte:options runes />

<script>
	import { render } from 'svelte/server';
	import { called, caught, map, pick, refs, rendered, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f16 as F16, f2 as F2, f23 as F23 } from './functions.svelte.js';
	let { p } = $props();
	let o115 = $state.raw(pick(115, () => [F23, F23, F23, F23]));
	caught(55, () => rendered(55, render(F2, { props: { p: p }, context: map(55, []) })));
	$effect(() => {
		called('$effect', 57);
		say(56, p);
	});
</script>

<F16 p={p + vars[0]} bind:this={refs[79]} /><o115.C p={4} />
