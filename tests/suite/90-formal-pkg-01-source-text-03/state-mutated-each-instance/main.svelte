<script>
	export const s = $state({});
</script>

{#each s.list as item}<input bind:value={item.a} />{/each}
