<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<blockquote>x</blockquote>
<blockquote onclick={f}>x</blockquote>
<blockquote onmousedown={f} onkeydown={f}>x</blockquote>
<blockquote tabindex="0">x</blockquote>
<blockquote tabindex="-1" onclick={f}>x</blockquote>
<blockquote tabindex>x</blockquote>
<blockquote aria-checked="true">x</blockquote>
<blockquote aria-label="l" aria-sort="none">x</blockquote>
<blockquote role="presentation" onclick={f}>x</blockquote>
<blockquote role="button" onclick={f}>x</blockquote>
<blockquote role="listbox">x</blockquote>
<blockquote role="gridcell">x</blockquote>
<blockquote autofocus>x</blockquote>
<blockquote scope="col">x</blockquote>
<blockquote accesskey="k">x</blockquote>
<blockquote alt="a" title="t">x</blockquote>
<blockquote href="/">x</blockquote>
<blockquote {...x}>x</blockquote>
