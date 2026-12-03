<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h6>x</h6>
<h6 onclick={f}>x</h6>
<h6 onmousedown={f} onkeydown={f}>x</h6>
<h6 tabindex="0">x</h6>
<h6 tabindex="-1" onclick={f}>x</h6>
<h6 tabindex>x</h6>
<h6 aria-checked="true">x</h6>
<h6 aria-label="l" aria-sort="none">x</h6>
<h6 role="presentation" onclick={f}>x</h6>
<h6 role="button" onclick={f}>x</h6>
<h6 role="listbox">x</h6>
<h6 role="gridcell">x</h6>
<h6 autofocus>x</h6>
<h6 scope="col">x</h6>
<h6 accesskey="k">x</h6>
<h6 alt="a" title="t">x</h6>
<h6 href="/">x</h6>
<h6 {...x}>x</h6>
