<svelte:options customRenderer="./e.js" />
<script>
	import { enter } from './record.js';
	import Dom from './Dom.svelte';
	enter("component N");
</script>
<n><Dom /></n>
