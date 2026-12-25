<script>
	import Child from './Child.svelte';
</script>

<svelte:boundary>
	<Child name="sibling" />
	<Child name="thrower" fail />
	{#snippet failed()}<i>failed</i>{/snippet}
</svelte:boundary>
<Child name="outside" />
