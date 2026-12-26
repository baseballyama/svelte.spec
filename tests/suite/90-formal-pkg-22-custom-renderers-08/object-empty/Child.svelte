<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
</script>
{state.s}
