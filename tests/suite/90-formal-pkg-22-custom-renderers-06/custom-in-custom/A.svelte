<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import E from './E.svelte';
	import H from './H.svelte';
	enter("component A");
</script>
<a><H /></a><E />
