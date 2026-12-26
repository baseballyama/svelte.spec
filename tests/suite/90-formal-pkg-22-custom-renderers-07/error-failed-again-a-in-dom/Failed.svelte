<svelte:options customRenderer="./a.js" />
<script>
	import { oops } from './record.js';
	let { b, c, error } = $props();
</script>
failed{oops(b && error !== 'b', 'b')}{oops(c, 'c')}
