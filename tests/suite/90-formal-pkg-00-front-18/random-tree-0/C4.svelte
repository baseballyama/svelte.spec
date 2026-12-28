<script>
	import { setContext } from 'svelte';
	import { render } from 'svelte/server';
	import { run } from './run.js';
	import C5 from './C5.svelte';

	render(C5, { context: new Map([['b', undefined], [-0, 'v']]) }).body;
	run(99, () => setContext(-0, 'v'));
</script>
