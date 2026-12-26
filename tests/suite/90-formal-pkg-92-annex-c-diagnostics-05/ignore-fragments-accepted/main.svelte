<script>
	let { x, tag, C, f } = $props();
</script>

<!-- svelte-ignore a11y_missing_attribute -->{#if x}<img src="a">{/if}
{#if x}<!-- svelte-ignore a11y_missing_attribute --> x <img src="a">{/if}
<!-- svelte-ignore a11y_missing_attribute -->{#if x}x{:else if tag}<img src="a">{/if}
{#if x}x{:else if tag}<!-- svelte-ignore a11y_missing_attribute --> x <img src="a">{/if}
<!-- svelte-ignore a11y_missing_attribute -->{#if x}x{:else}<img src="a">{/if}
{#if x}x{:else}<!-- svelte-ignore a11y_missing_attribute --> x <img src="a">{/if}
<!-- svelte-ignore a11y_missing_attribute -->{#each x as y}<img src="a">{/each}
{#each x as y}<!-- svelte-ignore a11y_missing_attribute --> x <img src="a">{/each}
<!-- svelte-ignore a11y_missing_attribute -->{#each x as y}x{:else}<img src="a">{/each}
{#each x as y}x{:else}<!-- svelte-ignore a11y_missing_attribute --> x <img src="a">{/each}
<!-- svelte-ignore a11y_missing_attribute -->{#await x}<img src="a">{/await}
{#await x}<!-- svelte-ignore a11y_missing_attribute --> x <img src="a">{/await}
<!-- svelte-ignore a11y_missing_attribute -->{#await x then y}<img src="a">{/await}
{#await x then y}<!-- svelte-ignore a11y_missing_attribute --> x <img src="a">{/await}
<!-- svelte-ignore a11y_missing_attribute -->{#await x}x{:then y}<img src="a">{/await}
{#await x}x{:then y}<!-- svelte-ignore a11y_missing_attribute --> x <img src="a">{/await}
<!-- svelte-ignore a11y_missing_attribute -->{#await x}x{:catch}<img src="a">{/await}
{#await x}x{:catch}<!-- svelte-ignore a11y_missing_attribute --> x <img src="a">{/await}
<!-- svelte-ignore a11y_missing_attribute -->{#key x}<img src="a">{/key}
{#key x}<!-- svelte-ignore a11y_missing_attribute --> x <img src="a">{/key}
<!-- svelte-ignore a11y_missing_attribute -->{#snippet s1()}<img src="a">{/snippet}
{#snippet s2()}<!-- svelte-ignore a11y_missing_attribute --> x <img src="a">{/snippet}
<!-- svelte-ignore a11y_missing_attribute --><C><img src="a"></C>
<C><!-- svelte-ignore a11y_missing_attribute --> x <img src="a"></C>
<!-- svelte-ignore a11y_missing_attribute --><svelte:boundary><img src="a"></svelte:boundary>
<svelte:boundary><!-- svelte-ignore a11y_missing_attribute --> x <img src="a"></svelte:boundary>
<!-- svelte-ignore a11y_missing_attribute --><svelte:element this={tag}><img src="a"></svelte:element>
<svelte:element this={tag}><!-- svelte-ignore a11y_missing_attribute --> x <img src="a"></svelte:element>
<!-- svelte-ignore a11y_missing_attribute --><div><p><img src="a"></p></div>
<div><p><!-- svelte-ignore a11y_missing_attribute --> x <img src="a"></p></div>
<!-- svelte-ignore a11y_missing_attribute --><svg><g><img src="a"></g></svg>
<svg><g><!-- svelte-ignore a11y_missing_attribute --> x <img src="a"></g></svg>
