<script>
	let x, tag, Comp;
</script>

{#if x}<label><svelte:self></svelte:self></label>{/if}
<label><svelte:component this={Comp}></svelte:component></label>
<label><svelte:component this={Comp}><svelte:fragment slot="s"></svelte:fragment></svelte:component></label>
{#if x}<label><svelte:self>x</svelte:self></label>{/if}
<label><svelte:component this={Comp}>x</svelte:component></label>
<label><svelte:component this={Comp}><svelte:fragment slot="s">x</svelte:fragment></svelte:component></label>
{#if x}<label><svelte:self><b>x</b></svelte:self></label>{/if}
<label><svelte:component this={Comp}><b>x</b></svelte:component></label>
<label><svelte:component this={Comp}><svelte:fragment slot="s"><b>x</b></svelte:fragment></svelte:component></label>
<template shadowrootmode="open"><label><b></b></label></template>
