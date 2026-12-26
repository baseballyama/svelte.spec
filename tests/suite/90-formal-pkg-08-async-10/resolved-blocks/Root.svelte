<script>
	let { q } = $props();
</script>

{#if await q('yes')}<b>one</b>{:else}<i>no</i>{/if}{#if await q('no')}<b>yes</b>{:else}<i>two</i><i>three</i>{/if}{#each await q('l') as k}<span title="{k}">item {k}</span>{/each}{#key await q('k')}<u>key</u>{/key}{#if await q('no')}nothing{/if}{#each await q('l0') as k}{k}{/each}end
