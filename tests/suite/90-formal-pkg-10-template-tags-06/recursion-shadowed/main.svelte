<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
</script>

{#snippet a(b)}<i>{@render b(1)}</i>{/snippet}{#snippet b(p)}<b>{p}</b>{/snippet}{#snippet c(p)}<u>{p}</u>{/snippet}
{@render a(c)}{@render a(b)}{#if true}{#snippet b(p)}<s>{p}{#if p > 1}{@render b(p - 1)}{/if}</s>{/snippet}{@render b(2)}{@render a(b)}{/if}
