<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h4>x</h4>
<h4 onclick={f}>x</h4>
<h4 onmousedown={f} onkeydown={f}>x</h4>
<h4 tabindex="0">x</h4>
<h4 tabindex="-1" onclick={f}>x</h4>
<h4 tabindex>x</h4>
<h4 aria-checked="true">x</h4>
<h4 aria-label="l" aria-sort="none">x</h4>
<h4 role="presentation" onclick={f}>x</h4>
<h4 role="button" onclick={f}>x</h4>
<h4 role="listbox">x</h4>
<h4 role="gridcell">x</h4>
<h4 autofocus>x</h4>
<h4 scope="col">x</h4>
<h4 accesskey="k">x</h4>
<h4 alt="a" title="t">x</h4>
<h4 href="/">x</h4>
<h4 {...x}>x</h4>
