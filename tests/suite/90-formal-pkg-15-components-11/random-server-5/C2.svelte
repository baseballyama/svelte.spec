<svelte:options runes />

<script>
	import { mount, onMount } from 'svelte';
	import { called, caught, get, host, opened, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f4 as F4 } from './functions.svelte.js';
	import C3 from './C3.svelte';
	let { p } = $props();
	$effect(() => {
		called('$effect', 6);
		caught(4, () => opened(4, mount(C3, { target: host(4), props: { p: 0 } })));
		get(5, 'a');
	});
	get(7, 'a');
	onMount(() => {
		called('onMount', 9);
		say(8, 6);
	});
	export function x() {
		return p + vars[1];
	}
</script>

<F4 p={1} />
