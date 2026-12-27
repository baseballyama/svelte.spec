<svelte:options runes />

<script>
	import { hydrate, mount, onMount, setContext } from 'svelte';
	import { called, host, map, opened } from './run.js';
	import { f11 as F11, f2 as F2, f5 as F5, f8 as F8 } from './functions.svelte.js';
	setContext('a', 'main');
	setContext('b', 'main');
	onMount(() => {
		called('onMount', 17);
		opened(8, mount(F2, { target: host(8), props: { p: 1 } }));
		opened(16, hydrate(F5, { target: host(16, true), props: { p: 2 } }));
	});
	$effect(() => {
		called('$effect', 34);
		opened(25, mount(F8, { target: host(25), props: { p: 3 }, context: map(25, [['b', 'option'], ['c', 'option']]) }));
		opened(33, hydrate(F11, { target: host(33, true), props: { p: 4 }, context: map(33, [['c', 'option']]) }));
	});
</script>
