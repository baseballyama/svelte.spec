<script>
	import { b } from './dep.js';
</script>

{#each [b] as outer}
	{@const b = 'inner'}
	<i>{outer}</i><i>{b}</i>
{:else}
	<i>{b}</i>
{/each}
<i>{b}</i>
