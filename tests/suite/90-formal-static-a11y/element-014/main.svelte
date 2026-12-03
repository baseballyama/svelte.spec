<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<code>x</code>
<code onclick={f}>x</code>
<code onmousedown={f} onkeydown={f}>x</code>
<code tabindex="0">x</code>
<code tabindex="-1" onclick={f}>x</code>
<code tabindex>x</code>
<code aria-checked="true">x</code>
<code aria-label="l" aria-sort="none">x</code>
<code role="presentation" onclick={f}>x</code>
<code role="button" onclick={f}>x</code>
<code role="listbox">x</code>
<code role="gridcell">x</code>
<code autofocus>x</code>
<code scope="col">x</code>
<code accesskey="k">x</code>
<code alt="a" title="t">x</code>
<code href="/">x</code>
<code {...x}>x</code>
