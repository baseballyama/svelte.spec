<script lang="ts">
	let xs = $state([1]);
</script>

{#each xs as a}<button onclick={() => { a! += 1; }}>x</button>
{/each}
