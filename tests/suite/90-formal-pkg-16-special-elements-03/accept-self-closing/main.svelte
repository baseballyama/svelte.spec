<script>
	import Child from './Child.svelte';
	export let nested = false;
</script>

<svelte:window/><svelte:document /><svelte:body
/><svelte:head/>
<p>a</p><svelte:element this={'div'}/><p>b</p><svelte:boundary/><p>c</p>
<svelte:component this={Child}/><p>d</p>
{#if !nested}<svelte:self nested={true} /><p>e</p>{/if}
<Child><svelte:fragment slot="x"/></Child><p>f</p>
