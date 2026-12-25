<script>
	import { b } from './dep.js';
</script>

{#each [{ v: 'item' }] as { v: b, w = b }}
	<i>{b}</i><i>{w}</i>
{/each}
