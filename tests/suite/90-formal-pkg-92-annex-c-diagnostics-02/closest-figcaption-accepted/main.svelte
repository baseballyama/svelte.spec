<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<figure><figcaption>x</figcaption></figure>
<div><figure><figcaption>x</figcaption></figure></div>
<figure><figure><figcaption>x</figcaption></figure></figure>
<svelte:element this={tag}><figcaption>x</figcaption></svelte:element>
<div><svelte:element this={"div"}><figcaption>x</figcaption></svelte:element></div>
<figure>{#if x}<figcaption>x</figcaption>{/if}</figure>
<figure>{#if x}a{:else if tag}a{:else}<figcaption>x</figcaption>{/if}</figure>
<figure>{#each x as y}<figcaption>x</figcaption>{:else}a{/each}</figure>
<figure>{#each x as y}a{:else}<figcaption>x</figcaption>{/each}</figure>
<figure>{#if x}a{:else if tag}<figcaption>x</figcaption>{/if}</figure>
<figure>{#await x}<figcaption>x</figcaption>{:then}a{/await}</figure>
<figure>{#await x}a{:then}<figcaption>x</figcaption>{/await}</figure>
<figure>{#await x then}<figcaption>x</figcaption>{:catch}a{/await}</figure>
<figure>{#await x}a{:catch}<figcaption>x</figcaption>{/await}</figure>
<figure>{#key x}<figcaption>x</figcaption>{/key}</figure>
<figure><Child><figcaption>x</figcaption></Child></figure>
<figure><Child>{#snippet s()}<figcaption>x</figcaption>{/snippet}</Child></figure>
<figure>{#snippet s()}<figcaption>x</figcaption>{/snippet}</figure>
<figure>{#if x}{#each x as y}<Child>{#key y}<figcaption>x</figcaption>{/key}</Child>{/each}{/if}</figure>
<figure><svelte:boundary><figcaption>x</figcaption></svelte:boundary></figure>
<template shadowrootmode="open"><slot><figure><figcaption>x</figcaption></figure></slot></template>
