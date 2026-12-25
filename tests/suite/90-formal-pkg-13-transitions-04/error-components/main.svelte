<script>
	import { listen, look, write } from './trace.svelte.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';

	export { write, listen };
</script>

<svelte:boundary>
	<div id="e1"></div>
	<C0 />
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
<svelte:boundary>
	<div id="e3"></div>
	{#key look(1)[0]}
		<C1 />
	{/key}
{#snippet failed()}<i>failed</i>{/snippet}</svelte:boundary>
