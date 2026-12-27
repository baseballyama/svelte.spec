<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { map, rendered } from './run.js';
	import C7 from './C7.svelte';
	setContext('k', 'inner');
	rendered(31, render(C7, { props: { p: 0 }, context: map(31, [['l', 2]]) }));
</script>

t32;
