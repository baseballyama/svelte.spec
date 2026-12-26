<script>
	import Child from './Child.svelte';
	let { q } = $props();
</script>

<svelte:boundary>{#if await q('c')}<b>{await q('x')}</b>{#if await q('d')}<Child {q} />{/if}{/if}{#each await q('l') as k}<s>{await q(`item${k}`)}</s>{/each}{#snippet pending()}<i>wait</i>{/snippet}</svelte:boundary>
