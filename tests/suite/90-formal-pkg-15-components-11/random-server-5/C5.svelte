<svelte:options runes />

<script>
	import { mount, setContext } from 'svelte';
	import { called, get, host, opened, pick } from './run.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	let { p } = $props();
	let o21 = $state.raw(pick(21, () => [C7, C7, C7, C7]));
	setContext('a', 44);
	setContext('b', 37);
	$effect(() => {
		called('$effect', 12);
		get(11, 'a');
	});
	opened(14, mount(C6, { target: host(14), props: { p: 0 } }));
</script>

<o21.C p={p} />
