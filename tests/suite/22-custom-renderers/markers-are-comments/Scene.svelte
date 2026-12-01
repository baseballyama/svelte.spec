<svelte:options customRenderer="./renderer.js" />
<script>
	import Child from './Child.svelte';
	let items = $state([1, 2]);
	let show = $state(true);
	export function update() { items = [2, 3, 1]; show = !show; }
</script>
{#snippet s(x)}<s>{x}</s>{/snippet}
<box>{#if show}<yes></yes>{:else}<no></no>{/if}</box>
{#each items as item (item)}<i>{item}</i>{/each}
{#key show}<k></k>{/key}
<Child>{@render s(1)}</Child>
<svelte:boundary><b></b></svelte:boundary>
{#await Promise.resolve(1) then v}<v>{v}</v>{/await}
