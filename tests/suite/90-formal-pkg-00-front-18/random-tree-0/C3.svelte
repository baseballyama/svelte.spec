<script>
	import { setContext } from 'svelte';
	import { run } from './run.js';

	run(99, () => setContext('a', 2));
</script>
