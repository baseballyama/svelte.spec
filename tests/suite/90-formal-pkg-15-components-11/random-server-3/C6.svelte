<svelte:options runes />

<script>
	import { mount, setContext } from 'svelte';
	import { host, opened, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C7 from './C7.svelte';
	let { p } = $props();
	setContext('b', 2);
	setContext('b', 1);
	say(12, 4);
	opened(14, mount(C7, { target: host(14), props: { p: 0 } }));
</script>

{p + vars[1]};t15;
