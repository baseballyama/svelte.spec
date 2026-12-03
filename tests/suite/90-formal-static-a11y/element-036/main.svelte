<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h5>x</h5>
<h5 onclick={f}>x</h5>
<h5 onmousedown={f} onkeydown={f}>x</h5>
<h5 tabindex="0">x</h5>
<h5 tabindex="-1" onclick={f}>x</h5>
<h5 tabindex>x</h5>
<h5 aria-checked="true">x</h5>
<h5 aria-label="l" aria-sort="none">x</h5>
<h5 role="presentation" onclick={f}>x</h5>
<h5 role="button" onclick={f}>x</h5>
<h5 role="listbox">x</h5>
<h5 role="gridcell">x</h5>
<h5 autofocus>x</h5>
<h5 scope="col">x</h5>
<h5 accesskey="k">x</h5>
<h5 alt="a" title="t">x</h5>
<h5 href="/">x</h5>
<h5 {...x}>x</h5>
