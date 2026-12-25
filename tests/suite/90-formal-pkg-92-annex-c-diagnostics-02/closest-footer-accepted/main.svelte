<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<article><footer role="contentinfo">x</footer></article>
<div><article><footer role="contentinfo">x</footer></article></div>
<article><article><footer role="contentinfo">x</footer></article></article>
<svelte:element this={tag}><footer role="contentinfo">x</footer></svelte:element>
<div><svelte:element this={"div"}><footer role="contentinfo">x</footer></svelte:element></div>
<article>{#if x}<footer role="contentinfo">x</footer>{/if}</article>
<article>{#if x}a{:else if tag}a{:else}<footer role="contentinfo">x</footer>{/if}</article>
<article>{#each x as y}<footer role="contentinfo">x</footer>{:else}a{/each}</article>
<article>{#each x as y}a{:else}<footer role="contentinfo">x</footer>{/each}</article>
<article>{#if x}a{:else if tag}<footer role="contentinfo">x</footer>{/if}</article>
<article>{#await x}<footer role="contentinfo">x</footer>{:then}a{/await}</article>
<article>{#await x}a{:then}<footer role="contentinfo">x</footer>{/await}</article>
<article>{#await x then}<footer role="contentinfo">x</footer>{:catch}a{/await}</article>
<article>{#await x}a{:catch}<footer role="contentinfo">x</footer>{/await}</article>
<article>{#key x}<footer role="contentinfo">x</footer>{/key}</article>
<article><Child><footer role="contentinfo">x</footer></Child></article>
<article><Child>{#snippet s()}<footer role="contentinfo">x</footer>{/snippet}</Child></article>
<article>{#snippet s()}<footer role="contentinfo">x</footer>{/snippet}</article>
<article>{#if x}{#each x as y}<Child>{#key y}<footer role="contentinfo">x</footer>{/key}</Child>{/each}{/if}</article>
<article><svelte:boundary><footer role="contentinfo">x</footer></svelte:boundary></article>
<template shadowrootmode="open"><slot><article><footer role="contentinfo">x</footer></article></slot></template>
<section><footer role="contentinfo">x</footer></section>
