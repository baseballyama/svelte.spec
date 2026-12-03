<script>
	import Thrower from './Thrower.svelte';
	let { show } = $props();
</script>

{#if show}
	<svelte:boundary onerror={() => console.log('onerror')}>
		<Thrower />

		{#snippet failed()}
			<p>failed</p>
		{/snippet}
	</svelte:boundary>

	<p>after</p>
{:else}
	<p>else</p>
{/if}

<p>end</p>
