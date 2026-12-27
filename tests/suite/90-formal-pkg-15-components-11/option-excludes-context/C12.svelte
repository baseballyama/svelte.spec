<svelte:options runes />

<script>
	import { mount, onMount, setContext } from 'svelte';
	import { called, host, map, opened } from './run.js';
	import C13 from './C13.svelte';
	setContext('l', 'inner');
	onMount(() => {
		called('onMount', 63);
		opened(62, mount(C13, { target: host(62), props: { p: 0 }, context: map(62, [['l', 4]]) }));
	});
</script>
