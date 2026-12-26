<script>
	let { xs } = $props();
</script>

{#each xs as x}{#key x.n}{#if x.n > 0}{x.t} <i class={x.t}>{x.t}</i>{/if}{/key}{#each x.l as y21}{#if y21.n > 2}{y21.t} {y21.t} {:else}{y21.t} <b>{y21.t}</b>{/if}{/each}{:else}none{/each}<p>end</p>
