<svelte:options runes={true} />

<script>
	import { setContext } from 'svelte';
	import { handlers, reset, run } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import { f1 } from './helpers.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 0));
	f1();
	handlers[0] = () => {
		inc(0);
	};
	handlers[1] = () => {
		inc(1);
	};
</script>

{#if states.now[1] % 2 === 0}
	{#if states.now[0] % 2 === 0}
		<C1 />
	{/if}
	<C3 />
{/if}
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
