<script lang="ts">
	let items: any = [{ a: 1, b: 2 }, { a: 3, b: 4 }];
	let n = 5;
</script>

{#each items as unknown as any[] as item, i}{item.b}{i}{/each}