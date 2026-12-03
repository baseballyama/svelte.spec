<script>
	let { snippets, snippet, optional } = $props();
</script>

<p>{@render snippets[snippet]()}</p>
<p>{@render snippets?.[snippet]?.()}</p>
<p>{@render snippets.foo()}</p>
<p>{@render snippets?.foo()}</p>
<p>{@render snippets?.foo?.()}</p>
<p>{@render snippets.foo?.()}</p>
<p>{@render (optional ?? snippets.bar)()}</p>
<p>{@render optional?.()}</p>
