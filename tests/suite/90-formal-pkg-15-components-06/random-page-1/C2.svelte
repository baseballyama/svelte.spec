<script>
	import { mount } from 'svelte';
	import { run, x } from './run.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';

	run(99, () => x[5]());
	mount(C3, { target: document.createElement('div') });
	run(99, () => x[5]());
</script>

<C4 />
