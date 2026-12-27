<svelte:options runes />

<script>
	import { mount, onDestroy, onMount } from 'svelte';
	import { called, host, opened, say } from './run.js';
	import C8 from './C8.svelte';
	let { p } = $props();
	onMount(() => {
		called('onMount', 25);
		say(24, 1);
	});
	onDestroy(() => {
		called('onDestroy', 27);
		say(26, p);
	});
	onMount(() => {
		called('onMount', 30);
		opened(29, mount(C8, { target: host(29), props: { p: 0 } }));
	});
	say(31, 2);
</script>

{p};
