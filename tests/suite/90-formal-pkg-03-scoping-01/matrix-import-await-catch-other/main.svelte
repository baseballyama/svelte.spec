<script>
	import { b } from './dep.js';
</script>

{#await Promise.reject('error')}
	<i>{b}</i>
{:then b}
	<b>{b}</b>
{:catch e}
	<b>{e}</b><b>{b}</b>
{/await}
<i>{b}</i>
