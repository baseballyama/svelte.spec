<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<dfn>x</dfn>
<dfn onclick={f}>x</dfn>
<dfn onmousedown={f} onkeydown={f}>x</dfn>
<dfn tabindex="0">x</dfn>
<dfn tabindex="-1" onclick={f}>x</dfn>
<dfn tabindex>x</dfn>
<dfn aria-checked="true">x</dfn>
<dfn aria-label="l" aria-sort="none">x</dfn>
<dfn role="presentation" onclick={f}>x</dfn>
<dfn role="button" onclick={f}>x</dfn>
<dfn role="listbox">x</dfn>
<dfn role="gridcell">x</dfn>
<dfn autofocus>x</dfn>
<dfn scope="col">x</dfn>
<dfn accesskey="k">x</dfn>
<dfn alt="a" title="t">x</dfn>
<dfn href="/">x</dfn>
<dfn {...x}>x</dfn>
