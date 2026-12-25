<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	export let v = '', node = undefined, o = {};
	$: w = v + 1;
	function f() {}
</script>
<Child bind:value={v} bind:this={node} let:item><box slot="a">{item}</box><svelte:fragment slot="b" let:x>{x}</svelte:fragment></Child>
<svelte:component this={Child} bind:value={v} bind:this={node} />
{#if v}<svelte:self bind:this={node} />{/if}
<box use:f use:f={v} {@attach f} class:on={v} style:color="red" {...o}></box>
<svelte:element this={v} use:f class:on={v} style:color={v}>{w}</svelte:element>
<svelte:boundary onerror={f}>{v}</svelte:boundary>
<slot name="c" {v}>g</slot>
{#each [1] as x (x)}{@const k = x}{k}{:else}d{/each}
{#await o then x}{x}{/await}
{#key v}{@debug v}{/key}
