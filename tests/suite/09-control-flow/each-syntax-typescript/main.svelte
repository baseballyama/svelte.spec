<script lang="ts">
	let a: unknown = [];
</script>

{#each a as string[] as item: string, i (item)}{item}{i}{/each}
