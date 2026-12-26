<svelte:options runes={true} />

<script>
	import { mount, onMount, setContext } from 'svelte';
	import { act, run } from './run.js';
	import { states } from './state.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';

	run(1, () => setContext('b', 1));
	$effect(() => {
		states.now[0];
		mount(C2, { target: document.createElement('div') });
	});
	run(9, () => onMount(() => {
		mount(C4, { target: document.createElement('div') });
	}));
</script>

<i use:act={() => {
	mount(C6, { target: document.createElement('div') });
}}></i>
<i {@attach () => {
	mount(C8, { target: document.createElement('div') });
}}></i>
