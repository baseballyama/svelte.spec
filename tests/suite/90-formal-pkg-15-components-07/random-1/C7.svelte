<svelte:options runes={true} />

<script>
	import { getContext, onMount } from 'svelte';
	import * as svelte from 'svelte';
	import { run, say, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f7 } from './helpers.svelte.js';
	import C8 from './C8.svelte';
	import C10 from './C10.svelte';

	let { children } = $props();
	run(26, () => svelte.beforeUpdate(() => {
		say(25);
	}));
	run(27, () => getContext('b'));
	run(30, () => onMount(() => {
		states.now[1];
		run(28, () => getContext('b'));
		return () => {
			say(29);
		};
	}));
</script>

<C8>
	<C10 />
</C8>
{@render children?.()}
{text(() => {
	f7();
})}
