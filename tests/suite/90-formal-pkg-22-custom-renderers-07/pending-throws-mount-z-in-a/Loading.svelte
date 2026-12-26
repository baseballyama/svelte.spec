<svelte:options customRenderer="./z.js" />
<script>
	import { oops } from './record.js';
	let { a } = $props();
</script>
loading{oops(a, 'a')}
