<script>
	import { onDestroy } from 'svelte';
	import { destroyed } from './log.js';

	onDestroy(() => destroyed.push('C'));
</script>
