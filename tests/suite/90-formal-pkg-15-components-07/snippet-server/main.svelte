<svelte:options runes={true} />

<script>
	import { getContext, hasContext, setContext } from 'svelte';
	import { deriveds, reset, run, text } from './run.js';
	import { resetState, states } from './state.svelte.js';
	import { f1 } from './helpers.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';

	reset();
	resetState();
	run(0, () => setContext('a', 'outer'));
	run(1, () => setContext('b', 'outer'));
	const d0 = $derived.by(() => {
		run(2, () => getContext('a'));
		run(3, () => getContext('b'));
		run(4, () => hasContext('c'));
		return {};
	});
	deriveds[0] = () => d0;
	deriveds[0]?.();
</script>

<C1>
	{#if states.now[0] % 2 === 0}
		<C3 />
		{text(() => {
			run(15, () => getContext('a'));
			run(16, () => getContext('b'));
			run(17, () => hasContext('c'));
		})}
	{/if}
	{text(() => {
		run(11, () => getContext('a'));
		run(12, () => getContext('b'));
		run(13, () => hasContext('c'));
		f1();
	})}
</C1>
{text(() => {
	run(21, () => getContext('a'));
	run(22, () => getContext('b'));
	run(23, () => hasContext('c'));
})}
