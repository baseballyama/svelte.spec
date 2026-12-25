<script>
	let xs = $state([{ a: 1 }]);
</script>

{#each xs as a}{#if a}{#each [1] as b}<button onclick={() => { b; a = 2; }}>x</button>
{/each}{/if}{/each}
