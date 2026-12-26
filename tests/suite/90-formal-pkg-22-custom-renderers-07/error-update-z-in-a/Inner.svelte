<svelte:options customRenderer="./a.js" />
<script>
	import { oops } from './record.js';
	let { a } = $props();
</script>
inner{oops(a, 'a')}
