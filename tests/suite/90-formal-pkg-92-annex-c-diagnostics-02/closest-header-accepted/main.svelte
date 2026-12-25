<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<section><header role="banner">x</header></section>
<div><section><header role="banner">x</header></section></div>
<section><section><header role="banner">x</header></section></section>
<svelte:element this={tag}><header role="banner">x</header></svelte:element>
<div><svelte:element this={"div"}><header role="banner">x</header></svelte:element></div>
<section>{#if x}<header role="banner">x</header>{/if}</section>
<section>{#if x}a{:else if tag}a{:else}<header role="banner">x</header>{/if}</section>
<section>{#each x as y}<header role="banner">x</header>{:else}a{/each}</section>
<section>{#each x as y}a{:else}<header role="banner">x</header>{/each}</section>
<section>{#if x}a{:else if tag}<header role="banner">x</header>{/if}</section>
<section>{#await x}<header role="banner">x</header>{:then}a{/await}</section>
<section>{#await x}a{:then}<header role="banner">x</header>{/await}</section>
<section>{#await x then}<header role="banner">x</header>{:catch}a{/await}</section>
<section>{#await x}a{:catch}<header role="banner">x</header>{/await}</section>
<section>{#key x}<header role="banner">x</header>{/key}</section>
<section><Child><header role="banner">x</header></Child></section>
<section><Child>{#snippet s()}<header role="banner">x</header>{/snippet}</Child></section>
<section>{#snippet s()}<header role="banner">x</header>{/snippet}</section>
<section>{#if x}{#each x as y}<Child>{#key y}<header role="banner">x</header>{/key}</Child>{/each}{/if}</section>
<section><svelte:boundary><header role="banner">x</header></svelte:boundary></section>
<template shadowrootmode="open"><slot><section><header role="banner">x</header></section></slot></template>
<article><header role="banner">x</header></article>
