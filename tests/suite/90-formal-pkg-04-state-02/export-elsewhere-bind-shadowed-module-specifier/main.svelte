<script module>
	let x = $state({ n: 1 });
	export { x as y };
</script>

{#each [{ n: 1 }] as { x }}<input bind:value={x.n} />{/each}
