<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<dialog>x</dialog>
<dialog onclick={f}>x</dialog>
<dialog onmousedown={f} onkeydown={f}>x</dialog>
<dialog tabindex="0">x</dialog>
<dialog tabindex="-1" onclick={f}>x</dialog>
<dialog tabindex>x</dialog>
<dialog aria-checked="true">x</dialog>
<dialog aria-label="l" aria-sort="none">x</dialog>
<dialog role="presentation" onclick={f}>x</dialog>
<dialog role="button" onclick={f}>x</dialog>
<dialog role="listbox">x</dialog>
<dialog role="gridcell">x</dialog>
<dialog autofocus>x</dialog>
<dialog scope="col">x</dialog>
<dialog accesskey="k">x</dialog>
<dialog alt="a" title="t">x</dialog>
<dialog href="/">x</dialog>
<dialog {...x}>x</dialog>
