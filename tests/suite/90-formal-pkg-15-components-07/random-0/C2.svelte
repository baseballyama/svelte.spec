<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, onDestroy } from 'svelte';
	import { run, say, text } from './run.js';
	import { states } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';

	let { children } = $props();
	run(7, () => onDestroy(() => {
		say(6);
	}));
</script>

<C3>
	{text(() => {
		states.now[0];
		run(17, () => getContext('a'));
	})}
</C3>
{@render children?.()}
<C5>
	<C6>
		{text(() => {
			states.now[1];
			run(30, () => getAllContexts());
		})}
	</C6>
</C5>
