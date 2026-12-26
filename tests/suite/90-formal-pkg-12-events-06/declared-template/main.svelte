<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

{#each [f] as onclick}<button {onclick}>a</button>{:else}<button {onkeydown}>a</button>{/each}
{#each [f] as { onclick }, onkeydown}<p><button {onclick} {onkeydown}>a</button></p>{/each}
{#snippet s(onclick)}<button {onclick}>a</button>{/snippet}
{#if e}{@const onclick = f}<button {onclick}>a</button>{/if}
{#await e then onclick}<button {onclick}>a</button>{/await}
{#await e}a{:catch onclick}<button {onclick}>a</button>{/await}
