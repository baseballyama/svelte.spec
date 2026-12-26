<svelte:options customRenderer="./z.js" />
<script>
	import { enter } from './record.js';
	import Deep from './Deep.svelte';
	import Same from './Same.svelte';
	enter("component Other");
</script>
<other><Same /><Deep /></other>
