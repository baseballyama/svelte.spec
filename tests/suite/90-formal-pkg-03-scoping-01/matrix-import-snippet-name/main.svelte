<script>
	import { b } from './dep.js';
</script>

{#if true}
	{#snippet b(n)}<i>{n}{typeof b}</i>{/snippet}
	{@render b(1)}
	<i>{typeof b}</i>
{/if}
<i>{b}</i>
