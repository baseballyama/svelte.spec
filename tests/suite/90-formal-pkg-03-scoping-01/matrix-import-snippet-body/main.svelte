<script>
	import { b } from './dep.js';
</script>

{#snippet row()}
	{@const b = 'inner'}
	<i>{b}</i>
{/snippet}
{@render row()}
<i>{b}</i>
