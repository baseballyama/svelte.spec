<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	let v = $state(''), node = $state(), o = $state({});
	function f() {}
</script>
<Child bind:value={v} bind:this={node} onpick={f}>{#snippet item(x)}<box>{x}</box>{/snippet}</Child>
<Child.Item bind:open={() => v, (x) => (v = x)} />
<box use:f use:f={v} {@attach f} class:on={v} class:v style:color="red" style:width|important={v} {...o}></box>
<svelte:element this={v} use:f {@attach f} class:on={v} style:color={v} onclick={f}>{v}</svelte:element>
<svelte:boundary onerror={f}>{v}{#snippet pending()}<box></box>{/snippet}{#snippet failed(e)}{e}{/snippet}</svelte:boundary>
{#if v}a{:else if o}b{:else}c{/if}
{#each [1] as x, i (x)}{x}{i}{:else}d{/each}
{#await o}e{:then x}{x}{:catch y}{y}{/await}
{#key v}{@const k = v}{const m = $derived(v)}{let n = $state(v)}{k}{m}{n}<box onclick={() => n++}></box>{@debug v}{/key}
{#snippet s(x)}{x}{/snippet}{@render s(v)}
