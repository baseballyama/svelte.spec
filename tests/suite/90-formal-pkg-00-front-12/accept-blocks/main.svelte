<script>
	let { list = [], p } = $props();
</script>

{#if list.length > 1}<b>1</b>{:else if p}2{:else}3{/if}
{#each list as { a, ...r }, i (a)}{a}{i}{r.b}{:else}none{/each}
{#each { length: 2 }, k}{k}{/each}
{#await p}wait{:then { v }}{v}{:catch e}{e}{/await}
{#await p then v}{v}{/await}
{#key p}{#snippet s(x, y = 1)}{x}{y}{/snippet}{@render s(1)}{/key}
