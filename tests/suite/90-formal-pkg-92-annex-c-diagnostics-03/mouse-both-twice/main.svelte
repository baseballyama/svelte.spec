<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<b onmouseover={f} onmouseout={f}>x</b>
<p onmouseout={f} onmouseover={f}>x</p>
<button onmouseout={f} onmouseover={f}>x</button>
<svelte:element this={tag} onmouseout={f} onmouseover={f}>x</svelte:element>
<my-element onmouseout={f} onmouseover={f}>x</my-element>
<canvas onmouseout={f} onmouseover={f}>x</canvas>
