<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<optgroup>x</optgroup>
<optgroup onclick={f}>x</optgroup>
<optgroup onmousedown={f} onkeydown={f}>x</optgroup>
<optgroup tabindex="0">x</optgroup>
<optgroup tabindex="-1" onclick={f}>x</optgroup>
<optgroup tabindex>x</optgroup>
<optgroup aria-checked="true">x</optgroup>
<optgroup aria-label="l" aria-sort="none">x</optgroup>
<optgroup role="presentation" onclick={f}>x</optgroup>
<optgroup role="button" onclick={f}>x</optgroup>
<optgroup role="listbox">x</optgroup>
<optgroup role="gridcell">x</optgroup>
<optgroup autofocus>x</optgroup>
<optgroup scope="col">x</optgroup>
<optgroup accesskey="k">x</optgroup>
<optgroup alt="a" title="t">x</optgroup>
<optgroup href="/">x</optgroup>
<optgroup {...x}>x</optgroup>
