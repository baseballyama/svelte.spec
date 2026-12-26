<svelte:options namespace="html" />
<script>
	import C from './C.svelte';
	export let s = 1;
</script>

<svelte:head></svelte:head>
<svelte:window />
<svelte:document />
<svelte:body />
<svelte:element this={'p'}></svelte:element>
<svelte:component this={C}><svelte:fragment slot="a"></svelte:fragment></svelte:component>
<svelte:boundary></svelte:boundary>
{#if s}<svelte:self />{/if}
