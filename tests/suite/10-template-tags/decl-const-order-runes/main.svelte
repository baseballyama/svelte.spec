<script>
	let n = $state(1);
</script>

<button onclick={() => n++}>inc</button>
{#if true}
	{const a = 10}
	{@const b = a + n}
	{let c = $derived(b * 2)}
	{@const d = c + 1}
	<p>{b} {c} {d}</p>
{/if}
