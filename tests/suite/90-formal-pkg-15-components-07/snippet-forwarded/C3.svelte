<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run, text } from './run.js';
	import { states } from './state.svelte.js';

	run(10, () => setContext('a', 3));
</script>

{text(() => {
	states.now[1];
	run(11, () => getAllContexts());
})}
