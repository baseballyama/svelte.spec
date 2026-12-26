<script>
	let { q } = $props();
</script>

<div>{#if await q('a')}a {#if await q('b')}<b title="{await q('t')}">{#if await q('c')}{await q('x')}{/if}</b>{/if}{#each await q('l') as k}<i>{await q(`item${k}`)}</i>{#if await q(`if${k}`)}<u>{await q('x')}</u>{/if}{/each}{/if} z</div><svelte:boundary>{#if await q('b')}<s>{await q('t')}</s>{/if}{#snippet failed()}failed{/snippet}</svelte:boundary>
