<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<html></html>
<html onclick={f}></html>
<html onmousedown={f} onkeydown={f}></html>
<html tabindex="0"></html>
<html tabindex="-1" onclick={f}></html>
<html tabindex></html>
<html aria-checked="true"></html>
<html aria-label="l" aria-sort="none"></html>
<html role="presentation" onclick={f}></html>
<html role="button" onclick={f}></html>
<html role="listbox"></html>
<html role="gridcell"></html>
<html autofocus></html>
<html scope="col"></html>
<html accesskey="k"></html>
<html alt="a" title="t"></html>
<html href="/"></html>
<html {...x}></html>
