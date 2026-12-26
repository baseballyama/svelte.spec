<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import N from './N.svelte';
	enter("component A");
</script>
<box><N /></box>
