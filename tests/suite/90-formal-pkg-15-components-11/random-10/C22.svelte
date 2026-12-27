<svelte:options runes />

<script>
	import { mount, onDestroy, onMount } from 'svelte';
	import { called, get, host, map, opened, pick } from './run.js';
	import { vars } from './state.svelte.js';
	import { f23 as F23, f25 as F25, f28 as F28 } from './functions.svelte.js';
	import C27 from './C27.svelte';
	let { p } = $props();
	let o100 = $state.raw(pick(100, () => [F28, F28, F28, F28]));
	onMount(() => {
		called('onMount', 68);
		get(66, 'a');
		get(67, 'b');
	});
	onMount(() => {
		called('onMount', 75);
		opened(73, mount(F23, { target: host(73), props: { p: 8 }, context: map(73, [['a', 15]]) }));
		get(74, 'b');
	});
	onDestroy(() => {
		called('onDestroy', 77);
		get(76, 'a');
	});
	onMount(() => {
		called('onMount', 79);
		get(78, 'w65');
	});
</script>

<div><F25 p={p + vars[1]} /></div><C27 p={p} /><o100.C p={7} />
