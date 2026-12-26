<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, hasContext, setContext } from 'svelte';
	import { handlers, reset, run, text } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 0));
	handlers[0] = () => {
		inc(0);
	};
	handlers[1] = () => {
		inc(1);
	};
</script>

<C1>
	{#if states.now[0] % 2 === 1}
		<C3 />
		{text(() => {
			states.now[1];
			run(9, () => getAllContexts());
		})}
	{/if}
	{text(() => {
		states.now[1];
		run(6, () => getContext('a'));
		run(7, () => getContext('b'));
		run(8, () => hasContext('c'));
	})}
</C1>
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
