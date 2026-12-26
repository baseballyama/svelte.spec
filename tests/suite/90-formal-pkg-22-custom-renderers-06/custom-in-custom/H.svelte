<svelte:options customRenderer="./h.js" />
<script>
	import { enter } from './record.js';
	import E from './E.svelte';
	import N from './N.svelte';
	enter("component H");
</script>
<h><N /><E /></h>
