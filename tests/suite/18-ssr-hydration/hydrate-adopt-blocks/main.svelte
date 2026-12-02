<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	let items = $state([1, 2]);
	let show = $state(true);
	let tag = $state('article');
	export const api = { hydrate, unmount, flushSync, Self };
</script>

{#snippet item(n)}<li>{n}</li>{/snippet}

Text at the top
<button onclick={() => { items.push(items.length + 1); show = !show; tag = 'aside'; }}>go</button>
{#if show}<p>shown</p>{:else}<p>hidden</p>{/if}
<ul>{#each items as n (n)}{@render item(n)}{/each}</ul>
{#key items.length}<b>{items.length}</b>{/key}
<Child><i>slotted</i></Child>
<svelte:element this={tag}>dynamic</svelte:element>
{@html '<span>raw</span>'}
