<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	let v = $state('parent');
</script>

<Child><svelte:fragment let:v let:o={{ a }}>{v}{a}{#if v}<b title={a}>{v}</b>{/if}</svelte:fragment><slot name="none" slot="x" let:v={w}>{w}{v}</slot></Child>
