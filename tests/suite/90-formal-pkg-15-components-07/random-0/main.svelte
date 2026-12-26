<svelte:options runes={true} />

<script>
	import { hasContext, mount, onDestroy } from 'svelte';
	import * as svelte from 'svelte';
	import { handlers, reset, run, say, text } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import { f1, f10 } from './helpers.svelte.js';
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
		run(32, () => hasContext('b'));
		run(34, () => svelte.beforeUpdate(() => {
			say(33);
		}));
		mount(C1, { target: document.createElement('div') });
	};
	run(1, () => onDestroy(() => {
		say(0);
	}));
	f1();
</script>

<C2>
	{text(() => {
		states.now[1];
		run(31, () => hasContext('a'));
	})}
</C2>
{text(() => {
	states.now[1];
	f10();
})}
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
<button onclick={() => handlers[2]()}>2</button>
