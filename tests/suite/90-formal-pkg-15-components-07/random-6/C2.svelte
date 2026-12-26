<svelte:options runes={true} />

<script>
	import { getContext, hasContext } from 'svelte';
	import { deriveds, run } from './run.js';
	import { states } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';

	let { children } = $props();
	const d1 = $derived.by(() => {
		states.now[0];
		run(5, () => hasContext('a'));
		return {};
	});
	deriveds[1] = () => d1;
	deriveds[1]?.();
	run(6, () => getContext('a'));
	$effect(() => {
		states.now[0];
		run(7, () => getContext('c'));
		deriveds[0]?.();
	});
</script>

{@render children?.()}
{@render children?.()}
<C3>
	<C5 />
</C3>
