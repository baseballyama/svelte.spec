<script>
	import One from './One.svelte';

	let show = $state(false);
	let release;
	const q = () => new Promise((fulfil) => (release = () => fulfil('a')));
</script>

<button onclick={() => (show = true)}>show</button>
<button onclick={() => release()}>resolve</button>

<svelte:boundary>
	<u>{$effect.pending()}</u>
	{#if show}<One {q} />{/if}
	{#snippet pending()}loading{/snippet}
</svelte:boundary>
