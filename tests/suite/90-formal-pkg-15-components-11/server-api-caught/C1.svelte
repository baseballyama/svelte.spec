<svelte:options runes />

<script>
	import { hydrate, mount, onDestroy, unmount } from 'svelte';
	import { called, caught, host, map, opened } from './run.js';
	import { f12 as F12 } from './functions.svelte.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
	import C5 from './C5.svelte';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
	caught(4, () => opened(4, mount(C2, { target: host(4), props: { p: 0 }, context: map(4, [['a', 1]]) })));
	caught(8, () => opened(8, hydrate(C3, { target: host(8, true), props: { p: 0 }, context: map(8, [['a', 1]]) })));
	caught(12, () => unmount(C4));
	onDestroy(() => {
		called('onDestroy', 25);
		caught(16, () => opened(16, mount(C5, { target: host(16), props: { p: 0 }, context: map(16, [['a', 1]]) })));
		caught(20, () => opened(20, hydrate(C6, { target: host(20, true), props: { p: 0 }, context: map(20, [['a', 1]]) })));
		caught(24, () => unmount(C7));
	});
</script>

<C8 p={1} /><F12 p={2} />
