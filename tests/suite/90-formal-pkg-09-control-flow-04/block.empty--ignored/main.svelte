<script>
	let x = $state(1), v = $state(1), w = $state(2);
	let list = $state([{ a: 1, b: [1, 2, 3] }]);
	let p = Promise.resolve(1);
</script>

<!-- svelte-ignore block_empty -->
{#if v} {/if}
<!-- svelte-ignore block_empty -->
<!-- c -->
<div>{#if v}{#key v} {/key}{/if}</div>
{#key v}
	<!-- svelte-ignore block_empty -->
	{#if v} {/if}
	{#if w} {/if}
{/key}
<!-- svelte-ignore a11y_missing_attribute -->
{#key v} {/key}
