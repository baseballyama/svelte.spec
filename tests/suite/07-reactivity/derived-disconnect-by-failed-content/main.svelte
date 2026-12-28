<script>
	let v = $state(1);
	const d = $derived(v === 1);

	function fail() {
		throw new Error('x');
	}
</script>

<button onclick={() => v++}>v</button>

{#if d}
	<svelte:boundary>
		{#snippet failed()}<b>failed</b>{/snippet}
		{d ? fail() : v}
	</svelte:boundary>
{/if}
