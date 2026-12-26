<script>
	let { xs } = $props();
</script>

{#each xs as x}{#each x.l as y22}{#each y22.l as y11}{y11.t} {:else}{y22.t} {/each}{/each}{x.t} {:else}none{/each}<p>end</p>
