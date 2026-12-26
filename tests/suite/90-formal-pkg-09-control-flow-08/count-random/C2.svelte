<script>
	let { xs } = $props();
</script>

{#each xs as x}{#each x.l as y21}<svelte:boundary><i data-v={y21.t}>{y21.t}</i><i class={y21.t}>{y21.t}</i></svelte:boundary>{#each y21.l as y11}<b>{y11.t}</b><i>{y11.t}</i>{/each}{:else}{#if x.n > 0}{x.t} {x.t} {:else if x.n % 2 === 0}<i>{x.t}</i><b class={x.t}>{x.t}</b>{/if}{/each}{/each}<p>end</p>
