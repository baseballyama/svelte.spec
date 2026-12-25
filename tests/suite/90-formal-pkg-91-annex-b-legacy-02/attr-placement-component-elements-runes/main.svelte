<script>
	import Child from './Child.svelte';
	let e = 'a';
	let name = 'a';
	let v = {};
	function f() {}
</script>

<svelte:component this={Child} slot="a" />
<div><svelte:component this={Child} slot={e} /></div>
<Child><div><svelte:component this={Child} slot /></div>{#if e}<svelte:self slot="a" /><Child slot={e} />{/if}</Child>
{#if e}<svelte:self slot={e} /><p><svelte:self slot="{e}b" /></p>{/if}
