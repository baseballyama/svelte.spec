<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	function plain() {}
	enter("component A");
</script>
{@render plain()}
