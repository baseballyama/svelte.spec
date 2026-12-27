<svelte:options runes />

<script>
	import { mount, onMount, setContext } from 'svelte';
	import { called, get, host, map, opened } from './run.js';
	import { vars } from './state.svelte.js';
	import { f15 as F15, f17 as F17, f19 as F19, f21 as F21, f23 as F23 } from './functions.svelte.js';
	let { p } = $props();
	setContext('w40', 70);
	$effect(() => {
		called('$effect', 58);
		opened(50, mount(F15, { target: host(50), props: { p: 2 }, context: map(50, [['w40', 22], ['a', 5]]) }));
		opened(57, mount(F17, { target: host(57), props: { p: 4 } }));
	});
	onMount(() => {
		called('onMount', 71);
		opened(69, mount(F19, { target: host(69), props: { p: 4 }, context: map(69, []) }));
		get(70, 'w34');
	});
</script>

<F21 p={p} /><div><F23 p={vars[0]} /></div>
