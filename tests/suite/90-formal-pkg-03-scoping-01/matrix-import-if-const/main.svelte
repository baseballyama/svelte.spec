<script>
	import { b } from './dep.js';
</script>

{#if true}
	{@const b = 'inner'}
	<i>{b}</i>
	{#if true}<i>{b}</i>{/if}
{:else}
	<i>{b}</i>
{/if}
{#if false}{@const b = 'other'}{b}{:else}<i>{b}</i>{/if}
<i>{b}</i>
