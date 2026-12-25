<svelte:options customRenderer={null} css="injected" />
<script>
	import { fade } from 'svelte/transition';
	import { flip } from 'svelte/animate';
	import Child from './Child.svelte';
	export let v = '', w = 0, node = undefined, xs = [1];
	function f() {}
</script>
{#if xs}<box><input bind:value={v} /></box>{/if}
{#each xs as x}{x}{:else}<box bind:this={node}></box>{/each}
<box><i bind:this={node}></i></box>
<Child><svelte:element this={'box'} bind:clientWidth={w}></svelte:element></Child>
{#snippet s()}<svelte:element this={'box'} bind:this={node}></svelte:element>{/snippet}{@render s()}
{#key v}<box transition:fade></box>{/key}
{#await v then x}<box in:fade={{ duration: 1 }}>{x}</box>{/await}
<svelte:boundary><svelte:element this={'box'} out:fade|global></svelte:element></svelte:boundary>
{#each xs as x (x)}<box animate:flip>{x}</box>{/each}
<box>{#each xs as x (x)}<b animate:flip={{ duration: 1 }}>{x}</b>{/each}</box>
<box><b on:click={f}></b></box>
<box><b on:click={f}></b></box>
<svelte:element this={'box'} on:tap></svelte:element>
{#if xs}<Child on:tap={f} />{/if}
<Child on:tap={f} />
<box></box><svelte:head><meta name="a" content="b" /></svelte:head>
<svelte:window />
<svelte:body use:f />
<style>:global(b) { color: red; }</style>
