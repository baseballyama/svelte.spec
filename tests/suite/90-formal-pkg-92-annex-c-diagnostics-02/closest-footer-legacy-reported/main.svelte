<script>
	let x, tag, Child;
	function f() {}
</script>

<div><slot><footer role="contentinfo">x</footer></slot></div>
<article><div><slot><footer role="contentinfo">x</footer></slot></div></article>
<slot><footer role="contentinfo">x</footer></slot>
<Child><svelte:fragment slot="a"><footer role="contentinfo">x</footer></svelte:fragment></Child>
<article><template shadowrootmode="open"><slot><slot><footer role="contentinfo">x</footer></slot></slot></template></article>
