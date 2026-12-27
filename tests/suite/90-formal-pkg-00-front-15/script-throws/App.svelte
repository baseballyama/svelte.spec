<script>
	import { onDestroy } from 'svelte';
	import { log } from './helpers.js';
	import Child from './Child.svelte';

	onDestroy(() => log('gone'));
</script>

a<Child p={log('p', 1)}></Child>{log('later')}
