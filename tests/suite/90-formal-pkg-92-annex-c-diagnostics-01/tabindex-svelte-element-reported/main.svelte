<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<svelte:element this={tag} tabindex="+3">x</svelte:element>
<svelte:element this={tag} tabindex=".5">x</svelte:element>
<svelte:element this={tag} tabindex="5.">x</svelte:element>
<svelte:element this={tag} tabindex="2.0">x</svelte:element>
<svelte:element this={tag} tabindex="1.5">x</svelte:element>
<svelte:element this={tag} tabindex="1e2">x</svelte:element>
<svelte:element this={tag} tabindex="1e-2">x</svelte:element>
<svelte:element this={tag} tabindex="1e400">x</svelte:element>
<svelte:element this={tag} tabindex="Infinity">x</svelte:element>
<svelte:element this={tag} tabindex=" 0x1F ">x</svelte:element>
<svelte:element this={tag} tabindex="0b11">x</svelte:element>
<svelte:element this={tag} tabindex="0o17">x</svelte:element>
<svelte:element this={tag} tabindex=" 7 ">x</svelte:element>
<svelte:element this={tag} tabindex="﻿7">x</svelte:element>
<svelte:element this={tag} tabindex="&#52;2">x</svelte:element>
<svelte:element this={tag} tabindex="9007199254740993">x</svelte:element>
<svelte:element this={tag} tabindex>x</svelte:element>
<svelte:element this={tag} tabindex=1>x</svelte:element>
<svelte:element this={tag} TabIndex="1">x</svelte:element>
<svelte:element this={tag} TABINDEX>x</svelte:element>
