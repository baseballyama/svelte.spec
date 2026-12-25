<script>
	import { listen, look, t1_0, t1_1, write } from './trace.svelte.js';

	export { write, listen };
</script>

{#if look(0).length}
	<div id="e1" in:t1_0.fn={t1_0.params} out:t1_1.fn={t1_1.params}></div>
{/if}
