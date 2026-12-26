<svelte:options runes={true} />

<script>
	import { getContext } from 'svelte';
	import * as svelte from 'svelte';
	import { act, deriveds, run, say, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f2 } from './helpers.svelte.js';
	import C4 from './C4.svelte';

	run(10, () => svelte.beforeUpdate(() => {
		say(9);
	}));
</script>

<C4>
	<i use:act={() => {
		run(15, () => getContext('a'));
		deriveds[3]?.();
	}}></i>
</C4>
{text(() => {
	states.now[0];
	f2();
	deriveds[2]?.();
})}
