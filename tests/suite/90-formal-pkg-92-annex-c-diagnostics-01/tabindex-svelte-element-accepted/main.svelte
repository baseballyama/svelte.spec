<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<svelte:element this={tag} tabindex="">x</svelte:element>
<svelte:element this={tag} tabindex=" ">x</svelte:element>
<svelte:element this={tag} tabindex="	
">x</svelte:element>
<svelte:element this={tag} tabindex="0">x</svelte:element>
<svelte:element this={tag} tabindex="-0">x</svelte:element>
<svelte:element this={tag} tabindex="-Infinity">x</svelte:element>
<svelte:element this={tag} tabindex="infinity">x</svelte:element>
<svelte:element this={tag} tabindex="NaN">x</svelte:element>
<svelte:element this={tag} tabindex="-0x1">x</svelte:element>
<svelte:element this={tag} tabindex="1_000">x</svelte:element>
<svelte:element this={tag} tabindex="1n">x</svelte:element>
<svelte:element this={tag} tabindex="1,5">x</svelte:element>
<svelte:element this={tag} tabindex="1 2">x</svelte:element>
<svelte:element this={tag} tabindex="٧">x</svelte:element>
<svelte:element this={tag} tabindex="abc">x</svelte:element>
<svelte:element this={tag} tabindex="true">x</svelte:element>
<svelte:element this={tag} tabindex={1}>x</svelte:element>
<svelte:element this={tag} tabindex={x}>x</svelte:element>
<svelte:element this={tag} tabindex="{1}">x</svelte:element>
<svelte:element this={tag} tabindex="1{x}">x</svelte:element>
<svelte:element this={tag} tab-index="1">x</svelte:element>
