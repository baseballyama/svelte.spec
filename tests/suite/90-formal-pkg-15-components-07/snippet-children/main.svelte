<svelte:options runes={true} />

<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { deriveds, handlers, reset, run, text } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 'outer'));
	run(1, () => setContext('b', 'outer'));
	const d0 = $derived.by(() => {
		states.now[0];
		run(2, () => getContext('a'));
		return {};
	});
	deriveds[0] = () => d0;
	handlers[0] = () => {
		inc(0);
	};
</script>

<C1>
	<C2 />
	{text(() => {
		states.now[0];
		run(8, () => getContext('a'));
		run(9, () => getContext('b'));
		run(10, () => hasContext('c'));
	})}
	{text(() => {
		deriveds[0]?.();
	})}
</C1>
{text(() => {
	states.now[0];
	run(3, () => getContext('a'));
})}
{text(() => {
	states.now[0];
	run(15, () => hasContext('c'));
})}
<button onclick={() => handlers[0]()}>0</button>
