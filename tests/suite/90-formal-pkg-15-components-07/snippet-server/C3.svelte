<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { deriveds, run } from './run.js';

	run(18, () => setContext('a', 'content'));
	run(19, () => getAllContexts());
	const d1 = $derived.by(() => {
		run(20, () => getAllContexts());
		return {};
	});
	deriveds[1] = () => d1;
	deriveds[1]?.();
</script>
