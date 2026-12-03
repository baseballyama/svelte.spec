<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h2>x</h2>
<h2 onclick={f}>x</h2>
<h2 onmousedown={f} onkeydown={f}>x</h2>
<h2 tabindex="0">x</h2>
<h2 tabindex="-1" onclick={f}>x</h2>
<h2 tabindex>x</h2>
<h2 aria-checked="true">x</h2>
<h2 aria-label="l" aria-sort="none">x</h2>
<h2 role="presentation" onclick={f}>x</h2>
<h2 role="button" onclick={f}>x</h2>
<h2 role="listbox">x</h2>
<h2 role="gridcell">x</h2>
<h2 autofocus>x</h2>
<h2 scope="col">x</h2>
<h2 accesskey="k">x</h2>
<h2 alt="a" title="t">x</h2>
<h2 href="/">x</h2>
<h2 {...x}>x</h2>
