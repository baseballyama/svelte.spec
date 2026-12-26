<script>
	import C from './C.svelte';
	import D from './D.svelte';
	let show = $state(true);
	let resolve;
	const promise = new Promise((r) => (resolve = r));
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => resolve('done')}>resolve</button>
<svelte:boundary>
	{#if show}<D />{/if}
	<C {promise} />
	{#snippet pending()}<i>pending</i>{/snippet}
</svelte:boundary>
