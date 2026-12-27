<svelte:options runes />

<script>
	import { mount, onMount } from 'svelte';
	import { called, get, host, map, opened } from './run.js';
	import { vars } from './state.svelte.js';
	import C5 from './C5.svelte';
	import C9 from './C9.svelte';
	let { p } = $props();
	onMount(() => {
		called('onMount', 8);
		get(6, 'b');
		get(7, 'b');
	});
	get(9, 'a');
	$effect(() => {
		called('$effect', 29);
		opened(28, mount(C5, { target: host(28), props: { p: 0 }, context: map(28, []) }));
	});
</script>

t30;{p};<div><C9 p={p + vars[1]} /></div>
