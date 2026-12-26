<svelte:options runes={true} />

<script>
	import { getContext, hasContext, mount, onMount, setContext } from 'svelte';
	import * as svelte from 'svelte';
	import { deriveds, handlers, reset, run, say, text } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import { f4 } from './helpers.svelte.js';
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
		run(20, () => getContext('c'));
		run(22, () => svelte.afterUpdate(() => {
			say(21);
		}));
		mount(C1, { target: document.createElement('div') });
	};
	run(1, () => setContext('c', 1));
	const d0 = $derived.by(() => {
		states.now[0];
		run(0, () => getContext('c'));
		return {};
	});
	deriveds[0] = () => d0;
	deriveds[0]?.();
	run(4, () => onMount(() => {
		states.now[1];
		run(2, () => hasContext('a'));
		deriveds[0]?.();
		return () => {
			say(3);
		};
	}));
</script>

<C2>
	{text(() => {
		states.now[0];
		run(18, () => getContext('c'));
	})}
</C2>
{text(() => {
	states.now[1];
	f4();
	deriveds[2]?.();
})}
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
<button onclick={() => handlers[2]()}>2</button>
