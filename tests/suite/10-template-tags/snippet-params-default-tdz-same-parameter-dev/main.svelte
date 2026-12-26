<script>
	import Pattern from './Pattern.svelte';
	import List from './List.svelte';
</script>

<svelte:boundary>
	<Pattern />
	{#snippet failed(e)}<p>{e.name}</p>{/snippet}
</svelte:boundary>
<svelte:boundary>
	<List />
	{#snippet failed(e)}<p>{e.name}</p>{/snippet}
</svelte:boundary>
