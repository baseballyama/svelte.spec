<script lang="ts">
	let n: number = 1;
</script>

{#snippet s(p: number)}
	<button onclick={() => ((p as any) = 2)}>{p}</button>
{/snippet}
{@render s(n)}
