<script module>
	export let x = $state({ n: 1 });
</script>

{#each [{ n: 1 }] as { x }}<input bind:value={x.n} />{/each}
