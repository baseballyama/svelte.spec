<svelte:options runes />

<script>
	import { mount, onMount } from 'svelte';
	import { called, get, host, opened, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f9 as F9 } from './functions.svelte.js';
	import C11 from './C11.svelte';
	let { p } = $props();
	$effect(() => {
		called('$effect', 43);
		say(32, 0);
		opened(42, mount(F9, { target: host(42), props: { p: 1 } }));
	});
	onMount(() => {
		called('onMount', 46);
		get(44, 'w3');
		get(45, 'b');
	});
	get(47, 'a');
	export function x() {
		return p + vars[0];
	}
</script>

<C11 p={p} bind:this={refs[56]} />
