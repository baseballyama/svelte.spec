<svelte:options runes={true} />

<script>
	import { onDestroy, onMount } from 'svelte';
	import * as svelte from 'svelte';
	import { handlers, reset, run, say } from './run.js';
	import { resetState } from './state.svelte.js';
	import { f1 } from './helpers.svelte.js';
	import C1 from './C1.svelte';

	reset();
	resetState();
	handlers[0] = () => {
		run(1, () => onMount(() => {
			say(0);
		}));
		run(3, () => onDestroy(() => {
			say(2);
		}));
		run(5, () => svelte.beforeUpdate(() => {
			say(4);
		}));
		run(7, () => svelte.afterUpdate(() => {
			say(6);
		}));
		f1();
	};
</script>

<C1 />
<button onclick={() => handlers[0]()}>0</button>
<button onclick={() => handlers[1]()}>1</button>
