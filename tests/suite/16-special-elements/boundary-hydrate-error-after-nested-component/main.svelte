<script>
	import A from './A.svelte';
	export const server = globalThis.document?.querySelector('main p');
	console.log('script');
	function boom() {
		throw new Error('oops');
	}
</script>

<p>x</p>
<!-- $effect.tracking() is false during server rendering and true in a template effect on the client -->
<svelte:boundary>
	<div><A /></div>
	<span>{$effect.tracking() ? boom() : 'server'}</span>
	{#snippet failed(error)}<i>failed: {error.message}</i>{/snippet}
</svelte:boundary>
<p>after</p>
