<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, hasContext, mount, onMount } from 'svelte';
	import { deriveds, handlers, reset, run, say, text } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import { f1, f2 } from './helpers.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

	reset();
	resetState();
	handlers[0] = () => {
		inc(0);
	};
	handlers[1] = () => {
		inc(1);
	};
	handlers[2] = () => {
		run(6, () => getContext('b'));
		run(8, () => onMount(() => {
			say(7);
		}));
		mount(C1, { target: document.createElement('div') });
	};
	f1();
	const d0 = $derived.by(() => {
		states.now[1];
		f2();
		return {};
	});
	deriveds[0] = () => d0;
	deriveds[0]?.();
</script>

<C2>
	{text(() => {
		states.now[0];
		run(5, () => getAllContexts());
		deriveds[0]?.();
	})}
</C2>
{text(() => {
	run(2, () => hasContext('c'));
	deriveds[0]?.();
})}
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
<button onclick={() => handlers[2]()}>2</button>
