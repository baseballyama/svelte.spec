<script>
	let { xs } = $props();
</script>

{#each xs as x}{#each x.l as y21 (y21.t)}<svelte:boundary><b>{y21.t}</b></svelte:boundary>{:else}{#key x.n}{x.t} <b>{x.t}</b>{/key}{/each}{/each}<p>end</p>
