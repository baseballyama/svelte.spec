<svelte:options customRenderer="./a.js" />
<script>
	import { oops } from './record.js';
	let { a } = $props();
</script>
loading{oops(a, 'a')}
