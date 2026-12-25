<script>
	import Child from './Child.svelte';

	let { first, second } = $props();

	await first.promise;
	const p = 1;
</script>

<svelte:boundary>
	<Child {p} promise={second.promise} />

	{#snippet pending()}pending{/snippet}
</svelte:boundary>
