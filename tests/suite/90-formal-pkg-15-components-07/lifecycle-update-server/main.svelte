<svelte:options runes={true} />

<script>
	import { getContext, onMount } from 'svelte';
	import * as svelte from 'svelte';
	import { reset, run, say } from './run.js';
	import { resetState } from './state.svelte.js';
	import { f1 } from './helpers.svelte.js';
	import C1 from './C1.svelte';

	reset();
	resetState();
	run(1, () => svelte.beforeUpdate(() => {
		say(0);
	}));
	f1();
	run(5, () => onMount(() => {
		say(4);
	}));
	run(6, () => getContext('a'));
</script>

<C1 />
