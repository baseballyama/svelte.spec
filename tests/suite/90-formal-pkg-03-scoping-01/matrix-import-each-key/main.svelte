<script>
	import { b } from './dep.js';
</script>

{#each ['item'] as b (console.log(b) ?? b)}
	<i>{b}</i>
{/each}
