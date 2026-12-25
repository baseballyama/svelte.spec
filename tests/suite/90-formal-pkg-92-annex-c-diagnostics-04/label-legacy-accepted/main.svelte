<script>
	let x, tag, Comp;
</script>

<label><Comp><svelte:fragment slot="s"></svelte:fragment></Comp></label>
<label><Comp><svelte:fragment slot="s">x</svelte:fragment></Comp></label>
<label><Comp><svelte:fragment slot="s"><b>x</b></svelte:fragment></Comp></label>
{#if x}<label><svelte:self><input></svelte:self></label>{/if}
<label><svelte:component this={Comp}><input></svelte:component></label>
<label><svelte:component this={Comp}><svelte:fragment slot="s"><input></svelte:fragment></svelte:component></label>
<label><Comp><svelte:fragment slot="s"><input></svelte:fragment></Comp></label>
{#if x}<label><svelte:self><b><select></select></b></svelte:self></label>{/if}
<label><svelte:component this={Comp}><b><select></select></b></svelte:component></label>
<label><svelte:component this={Comp}><svelte:fragment slot="s"><b><select></select></b></svelte:fragment></svelte:component></label>
<label><Comp><svelte:fragment slot="s"><b><select></select></b></svelte:fragment></Comp></label>
{#if x}<label><svelte:self><Comp></Comp></svelte:self></label>{/if}
<label><svelte:component this={Comp}><Comp></Comp></svelte:component></label>
<label><svelte:component this={Comp}><svelte:fragment slot="s"><Comp></Comp></svelte:fragment></svelte:component></label>
<label><Comp><svelte:fragment slot="s"><Comp></Comp></svelte:fragment></Comp></label>
<label><slot></slot></label>
<label><b><slot name="s">x</slot></b></label>
<template shadowrootmode="open"><label><slot></slot></label></template>
