<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { get, map, rendered } from './run.js';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	setContext('l', 'main');
	rendered(10, render(C2, { props: { p: 0 }, context: map(10, [['given', 1], ['k', 'option']]) }));
	rendered(20, render(C4, { props: { p: 0 }, context: map(20, []) }));
	get(21, 'k');
</script>

<C6 p={0} /><C9 p={0} />
