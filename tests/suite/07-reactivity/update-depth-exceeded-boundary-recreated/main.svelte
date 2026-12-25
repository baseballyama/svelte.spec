<script>
	import Loop from './Loop.svelte';

	let go = $state(false);
	let k = $state(0);
	let runs = 0;

	$effect(() => {
		if (!go) return;
		if (++runs > 50000) {
			if (runs === 50001) console.log('gave up');
			return;
		}
		k += 1;
	});
</script>

<button onclick={() => (go = true)}>go</button>
{#if go}
	{#key k}
		<svelte:boundary onerror={() => {}}>
			<Loop />
			{#snippet failed()}<p>failed</p>{/snippet}
		</svelte:boundary>
	{/key}
{/if}
