<svelte:options runes={true} />

<script>
	import { hasContext, mount, onDestroy } from 'svelte';
	import * as svelte from 'svelte';
	import { act, deriveds, handlers, reset, run, say, text } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import { f1, f16, f6 } from './helpers.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';

	reset();
	resetState();
	handlers[0] = () => {
		inc(0);
	};
	handlers[1] = () => {
		inc(1);
	};
	handlers[2] = () => {
		run(40, () => hasContext('b'));
		run(42, () => svelte.afterUpdate(() => {
			say(41);
		}));
		mount(C1, { target: document.createElement('div') });
	};
	const d0 = $derived.by(() => {
		states.now[1];
		f1();
		return {};
	});
	deriveds[0] = () => d0;
	deriveds[0]?.();
	run(2, () => onDestroy(() => {
		say(1);
	}));
	run(4, () => svelte.afterUpdate(() => {
		say(3);
	}));
</script>

<C2>
	<i use:act={() => {
		f6();
		deriveds[1]?.();
	}}></i>
</C2>
<C6>
	{text(() => {
		states.now[0];
		f16();
	})}
</C6>
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
<button onclick={() => handlers[2]()}>2</button>
