<svelte:options runes />

<script>
	import { hydrate, mount, onMount, setContext } from 'svelte';
	import { called, host, map, opened } from './run.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	import C10 from './C10.svelte';
	import C12 from './C12.svelte';
	setContext('k', 'main');
	opened(10, mount(C2, { target: host(10), props: { p: 0 }, context: map(10, [['given', 1]]) }));
	opened(20, mount(C4, { target: host(20), props: { p: 0 }, context: map(20, []) }));
	onMount(() => {
		called('onMount', 41);
		opened(30, mount(C6, { target: host(30), props: { p: 0 }, context: map(30, [['given', 2]]) }));
		opened(40, hydrate(C8, { target: host(40, true), props: { p: 0 }, context: map(40, [['given', 3]]) }));
	});
	$effect(() => {
		called('$effect', 52);
		opened(51, hydrate(C10, { target: host(51, true), props: { p: 0 }, context: map(51, []) }));
	});
</script>

<C12 p={0} />
