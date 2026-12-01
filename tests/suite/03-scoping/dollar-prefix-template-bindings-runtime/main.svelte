<script>
	let items = $state([1, 2]);
</script>

{#each items as $item, $i ($item)}
	{@const $c = $item * 10}
	<p>{$i}:{$c}</p>
{/each}

{#snippet $s($p)}
	<p>{$p}</p>
{/snippet}
{@render $s('param')}
