<script>
	let { xs } = $props();
</script>

{#each xs as x (x.t)}{#await x}<svelte:boundary><i title={x.t}>{x.t}</i></svelte:boundary>{:then y22}{y22.t} {#each y22.l as y11 (y11.t)}<b title={y11.t}>{y11.t}</b><i class={y11.t}>{y11.t}</i>{:else}<b>{y22.t}</b><b class={y22.t}>{y22.t}</b>{/each}{/await}{x.t} {/each}<p>end</p>
