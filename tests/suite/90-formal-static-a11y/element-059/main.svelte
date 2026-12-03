<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<object>x</object>
<object onclick={f}>x</object>
<object onmousedown={f} onkeydown={f}>x</object>
<object tabindex="0">x</object>
<object tabindex="-1" onclick={f}>x</object>
<object tabindex>x</object>
<object aria-checked="true">x</object>
<object aria-label="l" aria-sort="none">x</object>
<object role="presentation" onclick={f}>x</object>
<object role="button" onclick={f}>x</object>
<object role="listbox">x</object>
<object role="gridcell">x</object>
<object autofocus>x</object>
<object scope="col">x</object>
<object accesskey="k">x</object>
<object alt="a" title="t">x</object>
<object href="/">x</object>
<object {...x}>x</object>
