<script>
	import Loading from './Loading.svelte';
	const never = new Promise(() => {});
	let n = $state(0);
</script>

<button onclick={() => n++}>{n}</button>
{#await never}<Loading name="await" />{/await}
<svelte:boundary>
	<p>content {n}</p>
	{#snippet pending()}<Loading name="boundary" />{/snippet}
</svelte:boundary>
