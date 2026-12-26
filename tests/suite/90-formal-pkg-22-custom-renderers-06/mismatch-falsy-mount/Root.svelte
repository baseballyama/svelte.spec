<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	enter("component Root");
</script>
x{@render (null ?? 0)?.()}
