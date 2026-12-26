<svelte:options runes={false} />

<script>
	import { afterUpdate, beforeUpdate, getContext, mount, onDestroy, onMount, setContext } from 'svelte';
	import { handlers, run, say } from './run.js';
	import C2 from './C2.svelte';

	run(12, () => setContext('a', 1));
	handlers[1] = () => {
		run(14, () => onMount(() => {
			say(13);
		}));
		mount(C2, { target: document.createElement('div') });
		run(19, () => onDestroy(() => {
			say(18);
		}));
		run(21, () => beforeUpdate(() => {
			say(20);
		}));
		run(23, () => afterUpdate(() => {
			say(22);
		}));
		run(24, () => getContext('a'));
	};
</script>
