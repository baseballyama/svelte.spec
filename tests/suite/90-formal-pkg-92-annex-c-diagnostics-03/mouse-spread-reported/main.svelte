<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<b onmouseover={f} {@attach f}>x</b>
<b onmouseover={f} aria-hidden="true">x</b>
<b onmouseover={f} role="none">x</b>
<b onmouseover={f} role={x}>x</b>
<b onmouseover={f} contenteditable>x</b>
<b onmouseover={f} tabindex="-1">x</b>
<b onmouseover={f} disabled>x</b>
<svelte:element this={tag} onmouseover={f} />
<b onmouseout={f} {@attach f}>x</b>
<b onmouseout={f} aria-hidden="true">x</b>
<b onmouseout={f} role="none">x</b>
<b onmouseout={f} role={x}>x</b>
<b onmouseout={f} contenteditable>x</b>
<b onmouseout={f} tabindex="-1">x</b>
<b onmouseout={f} disabled>x</b>
<svelte:element this={tag} onmouseout={f} />
<b onmouseover={f} onmouseout={f} {@attach f}>x</b>
<b onmouseover={f} onmouseout={f} aria-hidden="true">x</b>
<b onmouseover={f} onmouseout={f} role="none">x</b>
<b onmouseover={f} onmouseout={f} role={x}>x</b>
<b onmouseover={f} onmouseout={f} contenteditable>x</b>
<b onmouseover={f} onmouseout={f} tabindex="-1">x</b>
<b onmouseover={f} onmouseout={f} disabled>x</b>
<svelte:element this={tag} onmouseover={f} onmouseout={f} />
