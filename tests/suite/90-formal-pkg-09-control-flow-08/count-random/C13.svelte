<script>
	let { xs } = $props();
</script>

{#each xs as x}{#if x.n > 1}{#each x.l as y12 (y12.t)}<b title={y12.t}>{y12.t}</b><b class={y12.t}>{y12.t}</b>{:else}{x.t} {/each}{#await x}{x.t} {:then y11}{y11.t} <b>{y11.t}</b>{/await}{:else}{#each x.l as y12}<i class={y12.t}>{y12.t}</i>{:else}<b class={x.t}>{x.t}</b><i>{x.t}</i>{/each}{x.t} {/if}{#each x.l as y21}{#if y21.n > 1}<i data-v={y21.t}>{y21.t}</i>{:else if y21.n % 2 === 0}{y21.t} {y21.t} {/if}{#each y21.l as y11 (y11.t)}<i class={y11.t}>{y11.t}</i>{y11.t} {:else}<b data-v={y21.t}>{y21.t}</b>{/each}{:else}{#if x.n > 1}<b class={x.t}>{x.t}</b>{:else if x.n % 2 === 0}{x.t} {:else}{x.t} {/if}{#each x.l as y11}<b>{y11.t}</b>{y11.t} {/each}{/each}{/each}<p>end</p>
