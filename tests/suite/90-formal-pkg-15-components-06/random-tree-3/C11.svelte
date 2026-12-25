<script>
	import { getContext } from 'svelte';
	import { run } from './run.js';
	import C12 from './C12.svelte';

	run(99, () => getContext(NaN));
	run(10, () => ({}));
</script>

<C12 />
