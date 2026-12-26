<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, hasContext, mount, onMount, setContext } from 'svelte';
	import { deriveds, handlers, reset, run, say, text } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C7 from './C7.svelte';
	import C11 from './C11.svelte';

	reset();
	resetState();
	handlers[0] = () => {
		inc(0);
	};
	handlers[1] = () => {
		inc(1);
	};
	handlers[2] = () => {
		run(49, () => getContext('c'));
		run(51, () => onMount(() => {
			say(50);
		}));
		mount(C1, { target: document.createElement('div') });
	};
	run(0, () => setContext('c', 1));
	run(24, () => onMount(() => {
		states.now[1];
		run(1, () => hasContext('a'));
		mount(C2, { target: document.createElement('div') });
		return () => {
			say(23);
		};
	}));
</script>

<C7>
	<C11>
		{text(() => {
			states.now[1];
			run(47, () => getAllContexts());
		})}
	</C11>
</C7>
{text(() => {
	states.now[1];
	run(48, () => getAllContexts());
	deriveds[1]?.();
})}
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
<button onclick={() => handlers[2]()}>2</button>
