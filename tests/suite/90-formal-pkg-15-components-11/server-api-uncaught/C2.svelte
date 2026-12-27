<svelte:options runes />

<script>
	import { mount, onDestroy } from 'svelte';
	import { called, host, opened, say } from './run.js';
	import C3 from './C3.svelte';
	onDestroy(() => {
		called('onDestroy', 2);
		say(1, 1);
	});
	opened(4, mount(C3, { target: host(4), props: { p: 0 } }));
	say(5, 2);
</script>

t6;
