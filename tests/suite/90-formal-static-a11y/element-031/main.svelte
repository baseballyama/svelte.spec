<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<form>x</form>
<form onclick={f}>x</form>
<form onmousedown={f} onkeydown={f}>x</form>
<form tabindex="0">x</form>
<form tabindex="-1" onclick={f}>x</form>
<form tabindex>x</form>
<form aria-checked="true">x</form>
<form aria-label="l" aria-sort="none">x</form>
<form role="presentation" onclick={f}>x</form>
<form role="button" onclick={f}>x</form>
<form role="listbox">x</form>
<form role="gridcell">x</form>
<form autofocus>x</form>
<form scope="col">x</form>
<form accesskey="k">x</form>
<form alt="a" title="t">x</form>
<form href="/">x</form>
<form {...x}>x</form>
