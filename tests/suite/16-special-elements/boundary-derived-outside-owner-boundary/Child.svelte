<script>
	let a = $state(0);
	let d = $derived.by(() => {
		if (a) throw new Error('d');
		return 'd';
	});

	export function fail() {
		a = 1;
	}
</script>

<svelte:boundary onerror={(e) => console.log('inner', e.message)}>
	<p>{a} {d}</p>
	{#snippet failed()}inner failed{/snippet}
</svelte:boundary>
