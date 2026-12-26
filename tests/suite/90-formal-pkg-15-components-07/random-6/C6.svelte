<svelte:options runes={true} />

<script>
	import { deriveds, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f15, f7 } from './helpers.svelte.js';
	import C7 from './C7.svelte';
	import C9 from './C9.svelte';

	let { children } = $props();
	f7();
</script>

<C7 />
{@render children?.()}
<C9>
	{text(() => {
		states.now[0];
		f15();
		deriveds[0]?.();
	})}
</C9>
