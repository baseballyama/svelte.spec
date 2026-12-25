<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<figcaption>x</figcaption>
<figure><div><figcaption>x</figcaption></div></figure>
<div><my-element><figcaption>x</figcaption></my-element></div>
<figure><svelte:element this={tag}><div><figcaption>x</figcaption></div></svelte:element></figure>
<div>{#key x}{#if x}<figcaption>x</figcaption>{/if}{/key}</div>
<div><Child><figcaption>x</figcaption></Child></div>
<figure><template shadowrootmode="open"><slot><figcaption>x</figcaption></slot></template></figure>
<svelte:head><figcaption>x</figcaption></svelte:head>
<section><figcaption>x</figcaption></section>
<article><figcaption>x</figcaption></article>
<dialog><figcaption>x</figcaption></dialog>
<header><figcaption>x</figcaption></header>
<main><figcaption>x</figcaption></main>
<template><figcaption>x</figcaption></template>
