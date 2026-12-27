<svelte:options runes />

<script>
	import { mount, onDestroy, onMount } from 'svelte';
	import { called, host, opened, say } from './run.js';
	import C3 from './C3.svelte';
	let { p } = $props();
	onMount(() => {
		called('onMount', 6);
		say(5, 1);
	});
	onDestroy(() => {
		called('onDestroy', 8);
		say(7, p);
	});
	onMount(() => {
		called('onMount', 11);
		opened(10, mount(C3, { target: host(10), props: { p: 0 } }));
	});
	say(12, 2);
</script>

{p};
