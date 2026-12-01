<script>
	let count = $state(0);
	let arg = $state(undefined);
</script>

<button onclick={() => count++}>inc</button>
<button onclick={() => (arg = arg === undefined ? 'x' : undefined)}>toggle</button>
{#snippet f(a = count)}<p>{a}</p>{/snippet}
{@render f(arg)}
