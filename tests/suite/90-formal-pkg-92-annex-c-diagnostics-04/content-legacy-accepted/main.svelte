<script>
	let x, tag, Comp;
</script>

<button><slot></slot></button>
{#if x}<button><svelte:self></svelte:self></button>{/if}
<button><svelte:component this={Comp}></svelte:component></button>
<template shadowrootmode="open"><button><slot>x</slot></button></template>
<h2><slot></slot></h2>
{#if x}<h2><svelte:self></svelte:self></h2>{/if}
<h2><svelte:component this={Comp}></svelte:component></h2>
<template shadowrootmode="open"><h2><slot>x</slot></h2></template>
