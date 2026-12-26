<script>
	let { xs } = $props();
</script>

{#each xs as x (x.t)}<svelte:boundary>{#each x.l as y11 (y11.t)}<i title={y11.t}>{y11.t}</i>{/each}</svelte:boundary>{:else}none{/each}<p>end</p>
