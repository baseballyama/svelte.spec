<svelte:options runes={true} />

<script>
	import { getAllContexts, hasContext, mount, onMount } from 'svelte';
	import { deriveds, handlers, reset, run, say, text } from './run.js';
	import { inc, resetState, states } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';

	reset();
	resetState();
	handlers[0] = () => {
		inc(0);
	};
	handlers[1] = () => {
		inc(1);
	};
	handlers[2] = () => {
		run(33, () => getAllContexts());
		run(35, () => onMount(() => {
			say(34);
		}));
		mount(C1, { target: document.createElement('div') });
	};
	const d0 = $derived.by(() => {
		states.now[1];
		run(0, () => hasContext('c'));
		return {};
	});
	deriveds[0] = () => d0;
	deriveds[0]?.();
</script>

<C2>
	{text(() => {
		states.now[1];
		run(17, () => getAllContexts());
	})}
</C2>
<C6>
	<C9 />
</C6>
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
<button onclick={() => handlers[2]()}>2</button>
