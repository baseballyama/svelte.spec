<script lang="ts">
	let items = $state([{ a: 1 }]);
</script>

<p>{#each items as item: { a: number }, i}{item.a}{i}{/each}|{#each items as { a }: { a: number }}{a}{/each}</p>
