<script>
	let { html, item, f } = $props();
</script>

{@html html}
{#if item}{@const { a, b: [c] } = item}{@const d = a + c}{d}{/if}
{@render f?.(1)}
{@debug html, item}
<p {@attach (n) => {}} {...item} {html}>{/* a comment */ html}</p>
