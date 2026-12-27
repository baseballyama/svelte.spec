<svelte:options runes />

<script>
	import { mount } from 'svelte';
	import { render } from 'svelte/server';
	import { caught, host, opened, rendered, say } from './run.js';
	import { f8 as F8 } from './functions.svelte.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C11 from './C11.svelte';
	import C13 from './C13.svelte';
	caught(28, () => rendered(28, render(C2, { props: { p: 0 } })));
	caught(29, () => rendered(29, render(C4, { props: { p: 0 } })));
	caught(30, () => rendered(30, render(F8, { props: { p: 0 } })));
	caught(31, () => rendered(31, render(C11, { props: { p: 0 } })));
	opened(33, mount(C13, { target: host(33), props: { p: 0 } }));
	say(34, 11);
</script>
