<script>
	import { onDestroy } from 'svelte';
	import { destroyed } from './log.js';
	import C from './C.svelte';

	onDestroy(() => destroyed.push('A'));
</script>

<div>A</div>
<C />
