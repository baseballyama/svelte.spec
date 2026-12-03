<script>
	import Child from './Child.svelte';
	import { reset } from './renderer.js';
	export const rstate = reset();
</script>
<svelte:boundary>
	<Child />
	{#snippet failed(error)}<p>{error.message}</p>{/snippet}
</svelte:boundary>
