<script>
	const obj = { s: null };
	function pick() {
		return a;
	}
</script>

{#snippet a(x = 'a')}<i>{x}</i>{/snippet}
{#snippet b()}<b>b</b>{/snippet}

<p>{@render a()}{@render a?.('o')}{@render (obj.s ?? b)()}{@render pick()('p')}{@render obj.s?.()}{@render (true ? a : b)('c')}</p>
