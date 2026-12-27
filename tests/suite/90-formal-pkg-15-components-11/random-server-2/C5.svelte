<svelte:options runes />

<script>
	import { mount, onDestroy, onMount } from 'svelte';
	import { called, host, opened, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C6 from './C6.svelte';
	let { p } = $props();
	onMount(() => {
		called('onMount', 10);
		say(9, vars[1]);
	});
	say(11, vars[0]);
	onDestroy(() => {
		called('onDestroy', 13);
		say(12, 3);
	});
	opened(15, mount(C6, { target: host(15), props: { p: 0 } }));
	export function x() {
		return p;
	}
</script>

{5};{vars[0]};t16;
