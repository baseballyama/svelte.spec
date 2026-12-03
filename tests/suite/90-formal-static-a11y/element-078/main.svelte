<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<textarea>x</textarea>
<textarea onclick={f}>x</textarea>
<textarea onmousedown={f} onkeydown={f}>x</textarea>
<textarea tabindex="0">x</textarea>
<textarea tabindex="-1" onclick={f}>x</textarea>
<textarea tabindex>x</textarea>
<textarea aria-checked="true">x</textarea>
<textarea aria-label="l" aria-sort="none">x</textarea>
<textarea role="presentation" onclick={f}>x</textarea>
<textarea role="button" onclick={f}>x</textarea>
<textarea role="listbox">x</textarea>
<textarea role="gridcell">x</textarea>
<textarea autofocus>x</textarea>
<textarea scope="col">x</textarea>
<textarea accesskey="k">x</textarea>
<textarea alt="a" title="t">x</textarea>
<textarea href="/">x</textarea>
<textarea {...x}>x</textarea>
