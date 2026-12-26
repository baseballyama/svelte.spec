<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	let { what } = $props();
	enter(what);
</script>
