<svelte:options runes={true} />

<script>
	import { setContext } from 'svelte';
	import { handlers, reset, run } from './run.js';
	import { resetState } from './state.svelte.js';
	import C1 from './C1.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 0));
</script>

<C1 />
<button onclick={() => handlers[0]()}>0</button>
