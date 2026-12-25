<script module>
	const s = $state({});
	export { s };
</script>

{#each s.list as item}<input bind:value={item.a} />{/each}
