<svelte:options runes={true} />

<script>
	import { hasContext, mount, onDestroy } from 'svelte';
	import { deriveds, run, say } from './run.js';
	import { states } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';

	run(3, () => onDestroy(() => {
		say(2);
	}));
	run(5, () => onDestroy(() => {
		say(4);
	}));
</script>

<C3>
	<i {@attach () => {
		states.now[1];
		run(9, () => hasContext('c'));
		deriveds[0]?.();
		mount(C4, { target: document.createElement('div') });
	}}></i>
</C3>
<C5 />
