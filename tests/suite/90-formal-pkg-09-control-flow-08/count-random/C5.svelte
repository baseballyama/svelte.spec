<script>
	let { xs } = $props();
</script>

{#each xs as x}<svelte:boundary><i>{x.t} </i></svelte:boundary>{x.t} {/each}<p>end</p>
