<script>
	import { hydrate, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	import Child from './Child.svelte';
	let { v = 's', n = 1, items = ['x', 'y'] } = $props();
	export const api = { hydrate, unmount, flushSync, Self };
</script>

{#snippet s(x)}<u>{x}</u>{/snippet}

{#if true}<p>if {v}</p>{/if}
{#each items as item}<i>{item}-{v}</i>{/each}
{#key 1}<b>{v}</b>{/key}
<Child {v} />
{@render s(v)}
<span>{n}</span>
