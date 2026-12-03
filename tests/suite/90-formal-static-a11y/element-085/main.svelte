<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<ul>x</ul>
<ul onclick={f}>x</ul>
<ul onmousedown={f} onkeydown={f}>x</ul>
<ul tabindex="0">x</ul>
<ul tabindex="-1" onclick={f}>x</ul>
<ul tabindex>x</ul>
<ul aria-checked="true">x</ul>
<ul aria-label="l" aria-sort="none">x</ul>
<ul role="presentation" onclick={f}>x</ul>
<ul role="button" onclick={f}>x</ul>
<ul role="listbox">x</ul>
<ul role="gridcell">x</ul>
<ul autofocus>x</ul>
<ul scope="col">x</ul>
<ul accesskey="k">x</ul>
<ul alt="a" title="t">x</ul>
<ul href="/">x</ul>
<ul {...x}>x</ul>
