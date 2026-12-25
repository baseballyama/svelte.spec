<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<header role="banner">x</header>
<section><div><header role="banner">x</header></div></section>
<div><my-element><header role="banner">x</header></my-element></div>
<section><svelte:element this={tag}><div><header role="banner">x</header></div></svelte:element></section>
<div>{#key x}{#if x}<header role="banner">x</header>{/if}{/key}</div>
<div><Child><header role="banner">x</header></Child></div>
<section><template shadowrootmode="open"><slot><header role="banner">x</header></slot></template></section>
<svelte:head><header role="banner">x</header></svelte:head>
<dialog><header role="banner">x</header></dialog>
<figure><header role="banner">x</header></figure>
<header><header role="banner">x</header></header>
<main><header role="banner">x</header></main>
<template><header role="banner">x</header></template>
