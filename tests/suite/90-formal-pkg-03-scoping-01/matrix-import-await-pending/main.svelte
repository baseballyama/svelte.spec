<script>
	import { b } from './dep.js';
</script>

{#await Promise.resolve('value')}
	<i>{b}</i>
{:then b}
	<b>{b}</b>
{/await}
<i>{b}</i>
