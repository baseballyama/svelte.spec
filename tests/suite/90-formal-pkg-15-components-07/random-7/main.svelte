<svelte:options runes={true} />

<script>
	import { getContext, mount, setContext } from 'svelte';
	import * as svelte from 'svelte';
	import { act, handlers, reset, run, say, text } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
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
		run(4, () => getContext('a'));
		run(6, () => svelte.afterUpdate(() => {
			say(5);
		}));
		mount(C1, { target: document.createElement('div') });
	};
	run(0, () => setContext('c', 1));
	run(1, () => setContext('a', 2));
</script>

<i use:act={() => {
	states.now[1];
	run(2, () => getContext('a'));
}}></i>
{text(() => {
	states.now[1];
	run(3, () => getContext('a'));
})}
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
<button onclick={() => handlers[2]()}>2</button>
