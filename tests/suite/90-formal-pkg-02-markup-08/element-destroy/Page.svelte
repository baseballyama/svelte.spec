<script>
	let { k, xs, t } = $props();
</script>

<div>{#if k > 1}<p><b>if</b></p>{:else}<i>else</i>{/if}{#each xs as x (x)}<u>{x}</u>{:else}<q>none</q>{/each}{#key k}<s>key</s>{/key}<svelte:element this={t}><em>{k}</em></svelte:element></div><p>stays</p>
