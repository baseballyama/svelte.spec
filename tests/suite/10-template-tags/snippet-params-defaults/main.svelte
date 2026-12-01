<script>
	function fallback(v) {
		console.log('default ' + v);
		return v;
	}
</script>

{#snippet s(a, b = fallback(a + 1))}<p>{a} {String(b)}</p>{/snippet}

{@render s(1)}
{@render s(1, undefined)}
{@render s(1, null)}
{@render s(1, 5)}
