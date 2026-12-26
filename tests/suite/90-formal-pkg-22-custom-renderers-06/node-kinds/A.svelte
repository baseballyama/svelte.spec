<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import Dom from './Dom.svelte';
	import X from './X.svelte';
	enter("component A");
</script>
<Dom /><box><X /></box>
