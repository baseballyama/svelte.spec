<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<footer role="contentinfo">x</footer>
<article><div><footer role="contentinfo">x</footer></div></article>
<div><my-element><footer role="contentinfo">x</footer></my-element></div>
<article><svelte:element this={tag}><div><footer role="contentinfo">x</footer></div></svelte:element></article>
<div>{#key x}{#if x}<footer role="contentinfo">x</footer>{/if}{/key}</div>
<div><Child><footer role="contentinfo">x</footer></Child></div>
<article><template shadowrootmode="open"><slot><footer role="contentinfo">x</footer></slot></template></article>
<svelte:head><footer role="contentinfo">x</footer></svelte:head>
<dialog><footer role="contentinfo">x</footer></dialog>
<figure><footer role="contentinfo">x</footer></figure>
<header><footer role="contentinfo">x</footer></header>
<main><footer role="contentinfo">x</footer></main>
<template><footer role="contentinfo">x</footer></template>
