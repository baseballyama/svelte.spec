<svelte:options customRenderer={null} />
<script>
	import Child from './Child.svelte';
	let { f } = $props();
</script>
{#if f}<div onclick={f}>x</div>{/if}
{#each [1] as x}<p onmouseover={f}>{x}</p>{/each}
<Child><ul onkeydown={f} role="tab"></ul></Child>
{#snippet s()}<video src="a"></video>{/snippet}{@render s()}
