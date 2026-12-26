<svelte:options runes={true} />

<script>
	import { getContext, onMount, setContext } from 'svelte';
	import { deriveds, handlers, reset, run } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import { f1 } from './helpers.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 0));
	const d0 = $derived.by(() => {
		run(2, () => onMount(() => {
			run(1, () => getContext('a'));
		}));
		f1();
		return {};
	});
	deriveds[0] = () => d0;
	deriveds[0]?.();
	handlers[0] = () => {
		inc(0);
	};
</script>

{#if states.now[0] % 2 === 0}
	<C1 />
	<C2 />
{/if}
<button onclick={() => handlers[0]()}>0</button>
