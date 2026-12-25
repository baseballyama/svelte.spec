<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<div autofocus>x</div>
<div autofocus={x}>x</div>
<div autofocus="false">x</div>
<div AUTOFOCUS>x</div>
<button autofocus>x</button>
<button autofocus={x}>x</button>
<button autofocus="false">x</button>
<button AUTOFOCUS>x</button>
<svelte:element this={tag} autofocus>x</svelte:element>
<svelte:element this={tag} autofocus={x}>x</svelte:element>
<svelte:element this={tag} autofocus="false">x</svelte:element>
<svelte:element this={tag} AUTOFOCUS>x</svelte:element>
<my-element autofocus>x</my-element>
<my-element autofocus={x}>x</my-element>
<my-element autofocus="false">x</my-element>
<my-element AUTOFOCUS>x</my-element>
<input autofocus {...rest}>
