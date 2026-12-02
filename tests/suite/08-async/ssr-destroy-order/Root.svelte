<script>
	import { onDestroy } from 'svelte';
	import { destroyed } from './log.js';
	import A from './A.svelte';
	import B from './B.svelte';

	onDestroy(() => destroyed.push('root'));
</script>

{#if await Promise.resolve(true)}
	<A />
{/if}
<B />
