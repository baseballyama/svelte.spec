<script>
	import { onDestroy } from 'svelte';
	import { destroyed } from './log.js';

	onDestroy(() => destroyed.push('B'));
	onDestroy(() => destroyed.push('B*'));
</script>

<div>B</div>
