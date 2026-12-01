<script>
	import Thrower from './Thrower.svelte';
</script>

<svelte:boundary onerror={(e) => console.log('outer ' + e.message)}>
	<p>outer content</p>
	<svelte:boundary>
		<Thrower code="inner" />
	</svelte:boundary>
	{#snippet failed()}<p>outer failed</p>{/snippet}
</svelte:boundary>
