<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<h1>x</h1>
<h1 onclick={f}>x</h1>
<h1 onmousedown={f} onkeydown={f}>x</h1>
<h1 tabindex="0">x</h1>
<h1 tabindex="-1" onclick={f}>x</h1>
<h1 tabindex>x</h1>
<h1 aria-checked="true">x</h1>
<h1 aria-label="l" aria-sort="none">x</h1>
<h1 role="presentation" onclick={f}>x</h1>
<h1 role="button" onclick={f}>x</h1>
<h1 role="listbox">x</h1>
<h1 role="gridcell">x</h1>
<h1 autofocus>x</h1>
<h1 scope="col">x</h1>
<h1 accesskey="k">x</h1>
<h1 alt="a" title="t">x</h1>
<h1 href="/">x</h1>
<h1 {...x}>x</h1>
