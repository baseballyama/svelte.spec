<script>
	import Thrower from './Thrower.svelte';
</script>

<svelte:boundary onerror={() => console.log('outer')}>
	<p>outer content</p>
	<svelte:boundary onerror={(e) => console.log('inner ' + e.message)}>
		<Thrower />
		{#snippet failed()}<p>inner failed</p>{/snippet}
	</svelte:boundary>
</svelte:boundary>
