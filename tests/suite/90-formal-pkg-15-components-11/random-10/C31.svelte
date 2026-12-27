<svelte:options runes />

<script>
	import { mount, onMount, setContext } from 'svelte';
	import { called, host, map, opened } from './run.js';
	import { f32 as F32, f34 as F34 } from './functions.svelte.js';
	setContext('w102', 29);
	setContext('a', 70);
	onMount(() => {
		called('onMount', 110);
		opened(109, mount(F32, { target: host(109), props: { p: 0 }, context: map(109, [['b', 16], ['a', 27]]) }));
	});
	export function x() {
		return 8;
	}
</script>

<div><F34 p={3} /></div>
