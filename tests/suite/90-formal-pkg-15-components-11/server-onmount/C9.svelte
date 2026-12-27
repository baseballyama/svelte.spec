<svelte:options runes />

<script>
	import { mount, onDestroy, onMount } from 'svelte';
	import { called, host, opened, say } from './run.js';
	import C10 from './C10.svelte';
	let { p } = $props();
	onMount(() => {
		called('onMount', 33);
		say(32, 1);
	});
	onDestroy(() => {
		called('onDestroy', 35);
		say(34, p);
	});
	onMount(() => {
		called('onMount', 38);
		opened(37, mount(C10, { target: host(37), props: { p: 0 } }));
	});
	say(39, 2);
</script>

{p};
