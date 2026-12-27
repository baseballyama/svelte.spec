<svelte:options runes />

<script>
	import { mount, onMount } from 'svelte';
	import { called, get, host, map, opened, pick, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f16 as F16, f21 as F21, f30 as F30, f9 as F9 } from './functions.svelte.js';
	import C5 from './C5.svelte';
	let { p } = $props();
	let o64 = $state.raw(pick(64, () => [F16, F16, F16, F16]));
	let o101 = $state.raw(pick(101, () => [F21, F21, F21, F21]));
	let o117 = $state.raw(pick(117, () => [F30, F30, F30, F30]));
	onMount(() => {
		called('onMount', 44);
		opened(21, mount(C5, { target: host(21), props: { p: 2 } }));
		opened(43, mount(F9, { target: host(43), props: { p: 0 }, context: map(43, [['b', 51]]) }));
	});
	get(45, 'b');
	say(46, vars[0]);
</script>

<o64.C p={p} /><o101.C p={p} /><o117.C p={p} />
