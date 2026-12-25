<script>
	let v = $state();
</script>

{#if v}{#each [1] as x}<p>{x}<audio bind:videoWidth={v}></audio></p>{/each}{/if}
