<script>
	let shown = $state(true);
</script>

{#snippet counter(label)}
	{let n = $state(0)}
	<button onclick={() => { n++; console.log(label + n); }}>{label} {n}</button>
{/snippet}
{@render counter('first')}
{@render counter('second')}
{#if shown}{let kept = $state(0)}<button onclick={() => kept++}>{kept}</button>{@render counter('third')}{/if}
<button onclick={() => (shown = shown === false)}>toggle</button>
