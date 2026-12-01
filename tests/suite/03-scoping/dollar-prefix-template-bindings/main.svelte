<script>
	let items = $state([1]);
	let p = $state(Promise.resolve(1));
</script>

{#each items as $item, $i ($item)}
	{@const $c = $item * 2}
	<p>{$i}{$c}</p>
{/each}

{#snippet $s($p)}
	<p>{$p}</p>
{/snippet}
{@render $s(1)}

{#await p then $v}
	<p>{$v}</p>
{:catch $e}
	<p>{$e}</p>
{/await}
