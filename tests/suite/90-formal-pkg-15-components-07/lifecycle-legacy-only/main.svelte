<svelte:options runes={true} />

<script>
	import { onMount } from 'svelte';
	import * as svelte from 'svelte';
	import { reset, run, say } from './run.js';
	import { resetState } from './state.svelte.js';
	import { f1 } from './helpers.svelte.js';
	import C1 from './C1.svelte';
	import C3 from './C3.svelte';

	reset();
	resetState();
	run(1, () => svelte.beforeUpdate(() => {
		say(0);
	}));
	f1();
	run(7, () => onMount(() => {
		say(6);
	}));
</script>

<C1 />
<C3 />
