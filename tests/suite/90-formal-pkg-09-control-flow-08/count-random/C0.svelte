<script>
	let { xs } = $props();
</script>

{#each xs as x (x.t)}{#if x.n > 0}<svelte:boundary>{x.t} {x.t} </svelte:boundary>{#await x}{x.t} {x.t} {:then y11}<b data-v={y11.t}>{y11.t}</b>{/await}{/if}{/each}<p>end</p>
