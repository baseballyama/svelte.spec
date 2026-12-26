<svelte:options customRenderer="./e.js" />
<script>
	import { enter } from './record.js';
	import Dom from './Dom.svelte';
	enter("component Root");
</script>
<box>{#if true}<Dom />{/if}</box>
