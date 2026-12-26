<script>
	import { enter } from './record.js';
	import C4 from './C4.svelte';
	let { q, children } = $props();
	enter("component C3");
</script>
<C4 p={q} q={children} />
