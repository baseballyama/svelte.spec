<script>
	let count = $state(1);
	const initial = await Promise.resolve(10);
	let doubled = $derived(await Promise.resolve(count * 2));
</script>

<button onclick={() => count++} class={await Promise.resolve('a')}>{initial}</button>
<p>{doubled} {await Promise.resolve(count)}</p>
{#if await Promise.resolve(true)}
	<span>{count}</span>
{/if}
