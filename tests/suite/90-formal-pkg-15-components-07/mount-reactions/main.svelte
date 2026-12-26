<svelte:options runes={true} />

<script>
	import { setContext } from 'svelte';
	import { handlers, reset, run } from './run.js';
	import { inc, resetState } from './state.svelte.js';
	import C1 from './C1.svelte';
	import C10 from './C10.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 0));
	handlers[0] = () => {
		inc(0);
	};
</script>

<C1 />
<C10 />
<button onclick={() => handlers[0]()}>0</button>
