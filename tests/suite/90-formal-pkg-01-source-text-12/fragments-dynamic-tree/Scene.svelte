<script>
	import Child from './Child.svelte';
	let { v, t, xs } = $props();
</script>{v}<b title={v} lang="x{v}y">{v}!</b>{#if v}{v}<i></i>{:else}<u></u>{v}{/if}{#each xs as x (x)}<em>{x}</em>,{:else}none{/each}<p>{#each xs as x}{x}{/each}</p>{#snippet s(y)}<s>{y}</s>{v}{/snippet}{@render s(v)}<Child v={v}>{v}<q></q></Child><svelte:element this={t} id={v}>{v}</svelte:element>{v}