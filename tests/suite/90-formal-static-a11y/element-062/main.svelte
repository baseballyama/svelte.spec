<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<option>x</option>
<option onclick={f}>x</option>
<option onmousedown={f} onkeydown={f}>x</option>
<option tabindex="0">x</option>
<option tabindex="-1" onclick={f}>x</option>
<option tabindex>x</option>
<option aria-checked="true">x</option>
<option aria-label="l" aria-sort="none">x</option>
<option role="presentation" onclick={f}>x</option>
<option role="button" onclick={f}>x</option>
<option role="listbox">x</option>
<option role="gridcell">x</option>
<option autofocus>x</option>
<option scope="col">x</option>
<option accesskey="k">x</option>
<option alt="a" title="t">x</option>
<option href="/">x</option>
<option {...x}>x</option>
