<script lang="ts">
	let a = $state([1]);
</script>

{#each a as item}
	<button onclick={() => (item! = 2)}>x</button>
{/each}
