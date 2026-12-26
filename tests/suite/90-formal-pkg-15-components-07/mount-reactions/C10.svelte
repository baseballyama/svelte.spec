<svelte:options runes={true} />

<script>
	import { mount, onMount } from 'svelte';
	import { run } from './run.js';
	import C11 from './C11.svelte';

	run(19, () => onMount(() => {
		mount(C11, { target: document.createElement('div') });
	}));
</script>
