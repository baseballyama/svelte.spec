<script>
	import { b } from './dep.js';
</script>

{#await { v: 'value' } then { v: b, w = b }}
	<i>{b}</i><i>{w}</i>
{/await}
