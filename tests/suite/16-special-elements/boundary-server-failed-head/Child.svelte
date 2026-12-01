<script>
	import Inner from './Inner.svelte';
	import Kept from './Kept.svelte';
	function fail() {
		throw new Error('x');
	}
</script>

<svelte:boundary>
	<Kept />
	{#snippet failed(e)}<p>not rendered</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<Inner />
	<p>{fail()}</p>
	{#snippet failed(e)}<p>failed {e.message}</p>{/snippet}
</svelte:boundary>
