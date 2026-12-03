<script lang="ts">
	import Child from './Child.svelte';
	const s = $state({ c: 0 });
</script>

<button onclick={() => s.c++}>inc</button>
<svelte:boundary>
	<Child {s} />
	{#snippet failed()}
		<p>failed</p>
	{/snippet}
</svelte:boundary>
