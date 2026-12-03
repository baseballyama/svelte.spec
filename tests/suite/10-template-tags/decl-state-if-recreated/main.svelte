<script>
	let visible = $state(true);
	let initial = $state(2);
</script>

<button onclick={() => (visible = !visible)}>toggle</button>
<button onclick={() => initial++}>initial</button>
{#if visible}
	{let counter = $state({ value: initial })}
	{let doubled = $derived(counter.value * 2)}
	{const suffix = ' total'}
	{const format = (value) => `${value}${suffix}`}
	<button onclick={() => (counter.value += 1)}>{counter.value}</button>
	<p>{format(doubled)}</p>
{/if}
