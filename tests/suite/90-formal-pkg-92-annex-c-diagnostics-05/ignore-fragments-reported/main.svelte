<script>
	let { x, tag, C, f } = $props();
</script>

{#if x}<!-- svelte-ignore a11y_missing_attribute -->{/if}<img src="a">
{#if x}x{:else if tag}<!-- svelte-ignore a11y_missing_attribute -->{/if}<img src="a">
{#if x}x{:else}<!-- svelte-ignore a11y_missing_attribute -->{/if}<img src="a">
{#each x as y}<!-- svelte-ignore a11y_missing_attribute -->{/each}<img src="a">
{#each x as y}x{:else}<!-- svelte-ignore a11y_missing_attribute -->{/each}<img src="a">
{#await x}<!-- svelte-ignore a11y_missing_attribute -->{/await}<img src="a">
{#await x then y}<!-- svelte-ignore a11y_missing_attribute -->{/await}<img src="a">
{#await x}x{:then y}<!-- svelte-ignore a11y_missing_attribute -->{/await}<img src="a">
{#await x}x{:catch}<!-- svelte-ignore a11y_missing_attribute -->{/await}<img src="a">
{#key x}<!-- svelte-ignore a11y_missing_attribute -->{/key}<img src="a">
{#snippet s3()}<!-- svelte-ignore a11y_missing_attribute -->{/snippet}<img src="a">
<C><!-- svelte-ignore a11y_missing_attribute --></C><img src="a">
<svelte:boundary><!-- svelte-ignore a11y_missing_attribute --></svelte:boundary><img src="a">
<svelte:element this={tag}><!-- svelte-ignore a11y_missing_attribute --></svelte:element><img src="a">
<div><p><!-- svelte-ignore a11y_missing_attribute --></p></div><img src="a">
<svg><g><!-- svelte-ignore a11y_missing_attribute --></g></svg><img src="a">
{#if x}<!-- svelte-ignore a11y_missing_attribute -->{:else}<img src="a">{/if}
{#if x}<!-- svelte-ignore a11y_missing_attribute --><b></b>{:else if tag}<img src="a">{/if}
{#each x as y}<!-- svelte-ignore a11y_missing_attribute -->{:else}<img src="a">{/each}
{#await x}<!-- svelte-ignore a11y_missing_attribute -->{:then}<img src="a">{/await}
{#await x}x{:then}<!-- svelte-ignore a11y_missing_attribute -->{:catch}<img src="a">{/await}
<!-- svelte-ignore a11y_missing_attribute --><b></b><img src="a">
<!-- svelte-ignore a11y_missing_attribute -->{x}<img src="a">
<img src="a"><!-- svelte-ignore a11y_missing_attribute -->
<h1><!-- svelte-ignore a11y_missing_attribute --></h1><img src="a">
<svelte:element this={tag}><!-- svelte-ignore a11y_missing_attribute --></svelte:element><img src="a">
