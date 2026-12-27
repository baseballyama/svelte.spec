<svelte:options runes />

<script>
	import { mount, onDestroy, onMount } from 'svelte';
	import { called, host, opened, say } from './run.js';
	import C5 from './C5.svelte';
	let { p } = $props();
	onMount(() => {
		called('onMount', 17);
		say(16, 1);
	});
	onDestroy(() => {
		called('onDestroy', 19);
		say(18, p);
	});
	onMount(() => {
		called('onMount', 22);
		opened(21, mount(C5, { target: host(21), props: { p: 0 } }));
	});
	say(23, 2);
</script>

{p};
