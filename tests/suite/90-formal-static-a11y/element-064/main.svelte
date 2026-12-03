<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<p>x</p>
<p onclick={f}>x</p>
<p onmousedown={f} onkeydown={f}>x</p>
<p tabindex="0">x</p>
<p tabindex="-1" onclick={f}>x</p>
<p tabindex>x</p>
<p aria-checked="true">x</p>
<p aria-label="l" aria-sort="none">x</p>
<p role="presentation" onclick={f}>x</p>
<p role="button" onclick={f}>x</p>
<p role="listbox">x</p>
<p role="gridcell">x</p>
<p autofocus>x</p>
<p scope="col">x</p>
<p accesskey="k">x</p>
<p alt="a" title="t">x</p>
<p href="/">x</p>
<p {...x}>x</p>
