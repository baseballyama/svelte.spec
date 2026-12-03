<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h3>x</h3>
<h3 onclick={f}>x</h3>
<h3 onmousedown={f} onkeydown={f}>x</h3>
<h3 tabindex="0">x</h3>
<h3 tabindex="-1" onclick={f}>x</h3>
<h3 tabindex>x</h3>
<h3 aria-checked="true">x</h3>
<h3 aria-label="l" aria-sort="none">x</h3>
<h3 role="presentation" onclick={f}>x</h3>
<h3 role="button" onclick={f}>x</h3>
<h3 role="listbox">x</h3>
<h3 role="gridcell">x</h3>
<h3 autofocus>x</h3>
<h3 scope="col">x</h3>
<h3 accesskey="k">x</h3>
<h3 alt="a" title="t">x</h3>
<h3 href="/">x</h3>
<h3 {...x}>x</h3>
