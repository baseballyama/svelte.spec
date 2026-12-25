<script>
	let xs = $state([{ a: 1 }]);
</script>

{#each xs as a}<button onclick={() => { a = 2; }}>x</button>
{/each}
