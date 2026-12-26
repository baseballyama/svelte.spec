<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, onMount, setContext } from 'svelte';
	import { deriveds, handlers, reset, run, text } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import { f1, f2 } from './helpers.svelte.js';
	import C1 from './C1.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 1));
	f1();
	const d0 = $derived.by(() => {
		states.now[0];
		run(2, () => setContext('a', 2));
		run(3, () => getContext('a'));
		return {};
	});
	deriveds[0] = () => d0;
	deriveds[0]?.();
	$effect(() => {
		states.now[0];
		run(4, () => setContext('a', 3));
		f2();
		run(6, () => getAllContexts());
	});
	run(9, () => onMount(() => {
		run(7, () => setContext('a', 4));
		run(8, () => getAllContexts());
	}));
	handlers[0] = () => {
		inc(0);
	};
	handlers[1] = () => {
		run(10, () => setContext('a', 5));
	};
</script>

{#if states.now[0] % 2 === 1}
	<C1 />
{/if}
{text(() => {
	run(13, () => setContext('a', 7));
	run(14, () => getAllContexts());
})}
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
