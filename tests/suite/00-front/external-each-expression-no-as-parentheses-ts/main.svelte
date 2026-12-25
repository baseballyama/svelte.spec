<script lang="ts">
	const items: unknown = [1, 2];
</script>

{#each (items as number[])}<p>x</p>{/each}
