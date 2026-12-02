<script>
	import Trigger from './Trigger.svelte';
	let mounted = $state(true);
	let broken = $state(false);
	let data = $derived(broken ? null : { value: 'ok' });
	let appContext = $derived(data.value);
</script>

<svelte:boundary>
	<button onclick={() => (broken = true)}>break</button>
	<button onclick={() => (mounted = false)}>unmount</button>
	{#if mounted}
		<Trigger getValue={() => appContext} />
	{/if}
	{#snippet failed()}<p>caught</p>{/snippet}
</svelte:boundary>
