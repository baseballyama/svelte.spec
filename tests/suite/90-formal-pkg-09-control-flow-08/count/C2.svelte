<script>
	let { xs } = $props();
</script>

<ul>{#each xs as x (x.id)}{#if x.n > 2}<b>{x.n}</b>{:else if x.n > 1}{x.id}!{:else}<i>low</i>{/if}<p>{#each x.l as y}<u>{y}</u>{:else}none{/each}</p>{#key x.id}{x.n}{/key}{:else}empty{/each}</ul><p>end</p>
