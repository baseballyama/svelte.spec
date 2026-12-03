<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<fieldset>x</fieldset>
<fieldset onclick={f}>x</fieldset>
<fieldset onmousedown={f} onkeydown={f}>x</fieldset>
<fieldset tabindex="0">x</fieldset>
<fieldset tabindex="-1" onclick={f}>x</fieldset>
<fieldset tabindex>x</fieldset>
<fieldset aria-checked="true">x</fieldset>
<fieldset aria-label="l" aria-sort="none">x</fieldset>
<fieldset role="presentation" onclick={f}>x</fieldset>
<fieldset role="button" onclick={f}>x</fieldset>
<fieldset role="listbox">x</fieldset>
<fieldset role="gridcell">x</fieldset>
<fieldset autofocus>x</fieldset>
<fieldset scope="col">x</fieldset>
<fieldset accesskey="k">x</fieldset>
<fieldset alt="a" title="t">x</fieldset>
<fieldset href="/">x</fieldset>
<fieldset {...x}>x</fieldset>
