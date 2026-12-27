<svelte:options runes />

<script>
	import { mount } from 'svelte';
	import { get, host, opened } from './run.js';
	import C12 from './C12.svelte';
	get(35, 'a');
	opened(37, mount(C12, { target: host(37), props: { p: 0 } }));
</script>

t38;
