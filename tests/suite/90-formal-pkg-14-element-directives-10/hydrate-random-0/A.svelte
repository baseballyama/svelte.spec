<svelte:options runes />
<script>
	let { n, c, xs, fns, children } = $props();
</script>

<div use:fns.d28>{#each xs as x (x)}<i class:on={c}>{x}</i>{n}<b {@attach fns.d32} style:color={c ? "red" : null}></b>{/each}</div>{@render children()}
