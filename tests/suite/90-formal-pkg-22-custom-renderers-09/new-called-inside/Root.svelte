<svelte:options customRenderer="./a.js" />
<script>
	import { log } from './record.js';
	import Child from './Child.svelte';
	let { a } = $props();
	log(a);
</script>
x<p>{a}</p><Child b={a} />
