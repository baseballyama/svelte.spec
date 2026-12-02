<script>
	import Foo from './Foo.svelte';

	const resolve = [];
	let show = $state(false);
</script>

<button onclick={() => (show = true)}>show</button>
<button onclick={() => resolve.shift()()}>resolve</button>

<svelte:boundary>
	{#if show}
		<Foo {resolve} />
	{/if}

	{#if $effect.pending()}
		<p>pending...</p>
	{/if}

	{#snippet pending()}
		<p>initializing...</p>
	{/snippet}
</svelte:boundary>
