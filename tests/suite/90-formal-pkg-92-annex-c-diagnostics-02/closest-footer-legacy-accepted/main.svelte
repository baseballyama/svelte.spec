<script>
	let x, tag, Child;
	function f() {}
</script>

<article><slot><footer role="contentinfo">x</footer></slot></article>
<article><svelte:component this={Child}><footer role="contentinfo">x</footer></svelte:component></article>
<article><slot shadowrootmode="open"><slot><footer role="contentinfo">x</footer></slot></slot></article>
<article><slot><slot name="b"><footer role="contentinfo">x</footer></slot></slot></article>
<article><svelte:element this={tag} shadowrootmode="open"><slot><footer role="contentinfo">x</footer></slot></svelte:element></article>
