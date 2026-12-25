<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<b onmouseover={f} {...rest}>x</b>
<b {...rest} onmouseover={f}>x</b>
<svelte:element this={tag} onmouseover={f} {...rest} />
<b onmouseout={f} {...rest}>x</b>
<b {...rest} onmouseout={f}>x</b>
<svelte:element this={tag} onmouseout={f} {...rest} />
<b onmouseover={f} onmouseout={f} {...rest}>x</b>
<b {...rest} onmouseover={f} onmouseout={f}>x</b>
<svelte:element this={tag} onmouseover={f} onmouseout={f} {...rest} />
