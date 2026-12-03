<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<li>x</li>
<li onclick={f}>x</li>
<li onmousedown={f} onkeydown={f}>x</li>
<li tabindex="0">x</li>
<li tabindex="-1" onclick={f}>x</li>
<li tabindex>x</li>
<li aria-checked="true">x</li>
<li aria-label="l" aria-sort="none">x</li>
<li role="presentation" onclick={f}>x</li>
<li role="button" onclick={f}>x</li>
<li role="listbox">x</li>
<li role="gridcell">x</li>
<li autofocus>x</li>
<li scope="col">x</li>
<li accesskey="k">x</li>
<li alt="a" title="t">x</li>
<li href="/">x</li>
<li {...x}>x</li>
