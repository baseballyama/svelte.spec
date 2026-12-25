<script>
	import Child from './Child.svelte';
	let failed = null;
</script>

<div><svelte:boundary />a</div>
<ul><li><svelte:boundary/>b<li>c</ul>
{#if true}<svelte:boundary {failed}/><b>d</b>{/if}
<Child><svelte:boundary onerror={() => {}}/><b>e</b></Child>
<svelte:boundary><svelte:boundary failed={null} /><b>f</b></svelte:boundary>
