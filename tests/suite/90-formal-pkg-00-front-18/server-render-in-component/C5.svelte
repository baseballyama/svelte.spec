<script>
	import { getContext, setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { run } from './run.js';
	import C6 from './C6.svelte';

	run(99, () => setContext('a', 2));
	render(C6, { context: new Map([]) }).body;
	run(99, () => getContext('a'));
</script>
