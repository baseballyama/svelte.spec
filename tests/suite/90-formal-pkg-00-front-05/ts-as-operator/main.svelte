<script lang="ts">
	let items: any = [{ a: 1, b: 2 }, { a: 3, b: 4 }];
	let n = 5;
</script>

{#each n && items as item}{item.a}{/each}