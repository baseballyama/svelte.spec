<script>
	let { xs } = $props();
</script>

{#each xs as x (x.t)}<b data-v={x.t}>{#each x.l as y11 (y11.t)}{y11.t} <b data-v={y11.t}>{y11.t}</b>{/each}</b><svelte:boundary>{#key x.n}<b title={x.t}>{x.t}</b><b>{x.t}</b>{/key}</svelte:boundary>{:else}none{/each}<p>end</p>
