<script>
	import { getAllContexts } from 'svelte';
	import { render } from 'svelte/server';
	import { run, x } from './run.js';
	import C6 from './C6.svelte';
	import C9 from './C9.svelte';
	import C12 from './C12.svelte';
	import C15 from './C15.svelte';

	render(C6).body;
	run(99, () => getAllContexts());
	render(C9, { context: new Map([['a', x[9]], [0, 1]]) }).body;
</script>

<C12 />
<C15 />
