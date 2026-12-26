<script>
	let { xs } = $props();
</script>

{#each xs as x (x.t)}{#key x.n}{#if x.n > 2}<i data-v={x.t}>{x.t}</i>{:else}{x.t} {/if}{#if x.n > 0}{x.t} {:else}<b>{x.t}</b>{x.t} {/if}{/key}{/each}<p>end</p>
