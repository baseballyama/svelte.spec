<script>
	let v = $state(undefined);
</script>

<button onclick={() => (v = v === undefined ? 'x' : undefined)}>toggle</button>
{#snippet s(a = 'def')}<p>{a}</p>{/snippet}
{@render s(v)}
