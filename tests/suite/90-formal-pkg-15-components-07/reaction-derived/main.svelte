<svelte:options runes={true} />

<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { deriveds, handlers, reset, run } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import { f1 } from './helpers.svelte.js';
	import C1 from './C1.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 1));
	const d0 = $derived.by(() => {
		states.now[0];
		run(1, () => getContext('a'));
		run(2, () => getContext('b'));
		run(3, () => hasContext('c'));
		return {};
	});
	deriveds[0] = () => d0;
	const d1 = $derived.by(() => {
		deriveds[0]?.();
		run(4, () => getContext('a'));
		return {};
	});
	deriveds[1] = () => d1;
	const d2 = $derived.by(() => {
		states.now[1];
		f1();
		return {};
	});
	deriveds[2] = () => d2;
	handlers[0] = () => {
		deriveds[2]?.();
	};
	handlers[1] = () => {
		inc(0);
	};
	handlers[2] = () => {
		inc(1);
		deriveds[2]?.();
		inc(0);
		deriveds[1]?.();
	};
</script>

<C1 />
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
<button onclick={() => handlers[2]()}>2</button>
