<script>
	import A from './A.svelte';
	export const server = globalThis.document?.querySelector('main p');
	function boom() {
		throw new Error('oops');
	}
</script>

<svelte:boundary onerror={(e) => console.log('outer', e.message)}>
	<p>x</p>
	<svelte:boundary onerror={(e) => console.log('inner', e.message)}>
		<div><A /></div>
		<span>{$effect.tracking() ? boom() : 'server'}</span>
		{#snippet failed()}<i>inner failed</i>{/snippet}
	</svelte:boundary>
	<p>content</p>
	{#snippet failed()}<i>outer failed</i>{/snippet}
</svelte:boundary>
<p>after</p>
