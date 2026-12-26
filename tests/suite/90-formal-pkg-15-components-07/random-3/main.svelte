<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, hasContext, mount, onMount, setContext } from 'svelte';
	import { act, handlers, reset, run, say, text } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import { f1 } from './helpers.svelte.js';
	import C1 from './C1.svelte';

	reset();
	resetState();
	handlers[0] = () => {
		inc(0);
	};
	handlers[1] = () => {
		inc(1);
	};
	handlers[2] = () => {
		run(4, () => hasContext('b'));
		run(6, () => onMount(() => {
			say(5);
		}));
		mount(C1, { target: document.createElement('div') });
	};
	run(1, () => setContext('a', 1));
	f1();
</script>

<i use:act={() => {
	states.now[0];
	run(2, () => getAllContexts());
}}></i>
{text(() => {
	run(3, () => getContext('b'));
})}
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
<button onclick={() => handlers[2]()}>2</button>
