<script lang="ts">
	let n: number = $state(1);
</script>

{#if true}
	{@const x: number = n}
	{x}
{/if}
