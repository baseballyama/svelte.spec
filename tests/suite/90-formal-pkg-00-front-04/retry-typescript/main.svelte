<script lang="ts">
	let x = 1;
</script>

{#snippet f<T>(a: T)}{a}{/snippet}{#each [1] as item: number}{item as number}{/each}