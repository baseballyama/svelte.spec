<script>
	import { b } from './dep.js';
</script>

{#if true}
	{let b = 'inner'}
	<i>{b}</i>
	{#if true}<i>{b}</i>{/if}
{/if}
<i>{b}</i>
