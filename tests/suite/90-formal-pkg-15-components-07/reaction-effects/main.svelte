<svelte:options runes={true} />

<script>
	import { setContext } from 'svelte';
	import { handlers, reset, run } from './run.js';
	import { inc, resetState } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 1));
	handlers[0] = () => {
		inc(0);
	};
	handlers[1] = () => {
		inc(1);
	};
</script>

<C1 />
<C3 />
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
