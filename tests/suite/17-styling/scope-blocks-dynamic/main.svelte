<script>
	import Wrapper from './Wrapper.svelte';
	let show = $state(true);
	let items = $state([1]);
	let key = $state(0);
	let tag = $state('div');
</script>

<button onclick={() => (show = !show)}>show</button>
<button onclick={() => items.push(items.length + 1)}>add</button>
<button onclick={() => key++}>key</button>
<button onclick={() => (tag = tag === 'div' ? 'section' : 'div')}>tag</button>

{#snippet item(/** @type {number} */ n)}<b class="t">{n}</b>{/snippet}

{#if show}<i class="t">if</i>{:else}<u class="t">else</u>{/if}
{#each items as n (n)}{@render item(n)}{/each}
{#key key}<s class="t">{key}</s>{/key}
<svelte:element this={tag} class="t">el</svelte:element>
<svelte:boundary><q class="t">boundary</q></svelte:boundary>
<Wrapper><em class="t">child</em></Wrapper>

<style>
	.t { color: red; }
</style>
