<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<iframe>x</iframe>
<iframe onclick={f}>x</iframe>
<iframe onmousedown={f} onkeydown={f}>x</iframe>
<iframe tabindex="0">x</iframe>
<iframe tabindex="-1" onclick={f}>x</iframe>
<iframe tabindex>x</iframe>
<iframe aria-checked="true">x</iframe>
<iframe aria-label="l" aria-sort="none">x</iframe>
<iframe role="presentation" onclick={f}>x</iframe>
<iframe role="button" onclick={f}>x</iframe>
<iframe role="listbox">x</iframe>
<iframe role="gridcell">x</iframe>
<iframe autofocus>x</iframe>
<iframe scope="col">x</iframe>
<iframe accesskey="k">x</iframe>
<iframe alt="a" title="t">x</iframe>
<iframe href="/">x</iframe>
<iframe {...x}>x</iframe>
