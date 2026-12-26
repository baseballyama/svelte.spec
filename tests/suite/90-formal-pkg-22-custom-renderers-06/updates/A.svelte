<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import B from './B.svelte';
	enter("component A");
</script>
<box>a</box><B />
