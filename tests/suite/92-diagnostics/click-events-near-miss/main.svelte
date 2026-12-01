<script>
	function f() {}
</script>

<div role="button" tabindex="0" onclick={f} onkeydown={f}></div>
<div role="button" tabindex="0" onclick={f} onkeyup={f}></div>
<div role="button" tabindex="0" onclick={f} onkeypress={f}></div>
<div role="presentation" onclick={f}></div>
<span role="none" onclick={f}></span>
<div role={r} onclick={f}></div>
<div aria-hidden="true" onclick={f}></div>
<div aria-hidden={h} onclick={f}></div>
<input type="hidden" onclick={f} />
<button onclick={f}>x</button>
<a href="/" onclick={f}>x</a>
<div onclick={f} {...rest}></div>
<svelte:element this={tag} role="button" tabindex="0" onclick={f}></svelte:element>
<div role onclick={f}></div>
