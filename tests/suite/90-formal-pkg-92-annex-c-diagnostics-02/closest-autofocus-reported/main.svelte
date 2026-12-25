<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<input AutoFocus={x}>
<dialog><div><input AutoFocus={x}></div></dialog>
<div><my-element><input AutoFocus={x}></my-element></div>
<dialog><svelte:element this={tag}><div><input AutoFocus={x}></div></svelte:element></dialog>
<div>{#key x}{#if x}<input AutoFocus={x}>{/if}{/key}</div>
<div><Child><input AutoFocus={x}></Child></div>
<dialog><template shadowrootmode="open"><slot><input AutoFocus={x}></slot></template></dialog>
<svelte:head><input AutoFocus={x}></svelte:head>
<section><input AutoFocus={x}></section>
<article><input AutoFocus={x}></article>
<figure><input AutoFocus={x}></figure>
<header><input AutoFocus={x}></header>
<main><input AutoFocus={x}></main>
<template><input AutoFocus={x}></template>
