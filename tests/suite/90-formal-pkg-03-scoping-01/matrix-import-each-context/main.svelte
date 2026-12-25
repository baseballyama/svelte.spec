<script>
	import { b } from './dep.js';
</script>

{#each [[b, 'item']] as [outer, b]}
	<i>{outer}</i><i>{b}</i>
	{#if true}<i>{b}</i>{/if}
{:else}
	<i>{b}</i>
{/each}
<i>{b}</i>
