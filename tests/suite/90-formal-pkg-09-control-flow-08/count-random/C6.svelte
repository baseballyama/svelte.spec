<script>
	let { xs } = $props();
</script>

{#each xs as x (x.t)}{#await x}{#if x.n > 0}<i>{x.t}</i>{/if}{#await x}{x.t} {:then y11}<i>{y11.t}</i>{/await}{:then y22}{#if y22.n > 0}{y22.t} {/if}{/await}{x.t} {/each}<p>end</p>
