<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

{#each [f] as onclick}{onclick}{:else}<button {onclick}>a</button>{/each}
{#snippet s(onclick)}{onclick}{/snippet}
<button {onclick}>a</button>
{#if e}{@const onclick = f}{onclick}{:else}<button {onclick}>a</button>{/if}
{#await e then onclick}{onclick}{:catch}<button {onclick}>a</button>{/await}
