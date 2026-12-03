<svelte:options customRenderer="./renderer.js" />
<script>
	import { greeting } from './Source.svelte';
	import DomChild from './DomChild.svelte';
</script>
<box><DomChild {greeting} /></box>
