<script>
	import { b } from './dep.js';
</script>

<i>{b}</i>
{#key b}
	{@const b = 'inner'}
	<p title={b}>{b}</p>
{/key}
<i>{b}</i>
