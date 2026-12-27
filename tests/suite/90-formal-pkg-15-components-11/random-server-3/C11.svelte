<svelte:options runes />

<script>
	import { mount, onMount, unmount } from 'svelte';
	import { called, caught, get, host, opened } from './run.js';
	import { f14 as F14 } from './functions.svelte.js';
	import C12 from './C12.svelte';
	import C13 from './C13.svelte';
	let { p } = $props();
	onMount(() => {
		called('onMount', 32);
		caught(29, () => unmount(C12));
		caught(31, () => opened(31, mount(C13, { target: host(31), props: { p: 0 } })));
	});
	get(33, 'a');
</script>

<F14 p={p} />t59;t60;
