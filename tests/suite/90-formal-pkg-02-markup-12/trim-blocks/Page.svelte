<script>
	import Child from './Child.svelte';
	let { v, tag } = $props();
</script><p>{#await v} 
 none {:then x} 
<b>a</b> {x} 
{/await}</p><svelte:element this={tag}> 
 t{v} </svelte:element><svelte:boundary>
 <u> u </u>
 </svelte:boundary><Child>
 {#snippet children()} 
 s{v}	{/snippet} </Child>{#if v === 1} 
 one {:else if v === 2} two
{:else}	{/if}