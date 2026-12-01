<script>
	class Store {
		static items = [{ n: 1 }];
	}
</script>

{#each Store.items as item}<button on:click={() => (item.n += 1)}>{item.n}</button>{/each}
