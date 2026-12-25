<script>
	let xs = $state([{ a: 1 }]);
</script>

{#each xs as { x, ...a }}<button onclick={() => { a = {}; }}>x</button>
{/each}
