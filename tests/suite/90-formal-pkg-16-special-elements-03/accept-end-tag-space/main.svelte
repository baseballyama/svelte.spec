<script>
	import Child from './Child.svelte';
	export let nested = false;
</script>

<svelte:window></svelte:window 
	><svelte:document></svelte:document 
	><svelte:body></svelte:body 
	>
<svelte:head><meta name="pkg" content="yes" /></svelte:head 
	>
<svelte:element this={'div'}>a</svelte:element 
	><svelte:boundary><p>b</p></svelte:boundary 
	><p>c</p>
<svelte:component this={Child}></svelte:component 
	><p>d</p>
{#if !nested}<svelte:self nested={true}></svelte:self 
	><p>e</p>{/if}
<Child><svelte:fragment slot="x"><p>x</p></svelte:fragment 
	></Child><p>f</p>
