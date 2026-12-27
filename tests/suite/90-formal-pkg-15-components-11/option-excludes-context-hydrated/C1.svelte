<svelte:options runes />

<script>
	import { hydrate, mount, onMount } from 'svelte';
	import { called, host, map, opened } from './run.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C8 from './C8.svelte';
	onMount(() => {
		called('onMount', 21);
		opened(10, mount(C2, { target: host(10), props: { p: 0 }, context: map(10, [['given', 2]]) }));
		opened(20, hydrate(C4, { target: host(20, true), props: { p: 0 }, context: map(20, [['given', 3]]) }));
	});
	$effect(() => {
		called('$effect', 32);
		opened(31, hydrate(C6, { target: host(31, true), props: { p: 0 }, context: map(31, []) }));
	});
</script>

<C8 p={0} />
