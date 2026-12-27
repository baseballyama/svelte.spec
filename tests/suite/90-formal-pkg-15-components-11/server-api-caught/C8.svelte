<svelte:options runes />

<script>
	import { hydrate, mount, unmount } from 'svelte';
	import { caught, host, map, opened } from './run.js';
	import C9 from './C9.svelte';
	import C10 from './C10.svelte';
	import C11 from './C11.svelte';
	caught(29, () => opened(29, mount(C9, { target: host(29), props: { p: 0 }, context: map(29, [['a', 1]]) })));
	caught(33, () => opened(33, hydrate(C10, { target: host(33, true), props: { p: 0 }, context: map(33, [['a', 1]]) })));
	caught(37, () => unmount(C11));
</script>

t38;
