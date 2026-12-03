<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<ins>x</ins>
<ins onclick={f}>x</ins>
<ins onmousedown={f} onkeydown={f}>x</ins>
<ins tabindex="0">x</ins>
<ins tabindex="-1" onclick={f}>x</ins>
<ins tabindex>x</ins>
<ins aria-checked="true">x</ins>
<ins aria-label="l" aria-sort="none">x</ins>
<ins role="presentation" onclick={f}>x</ins>
<ins role="button" onclick={f}>x</ins>
<ins role="listbox">x</ins>
<ins role="gridcell">x</ins>
<ins autofocus>x</ins>
<ins scope="col">x</ins>
<ins accesskey="k">x</ins>
<ins alt="a" title="t">x</ins>
<ins href="/">x</ins>
<ins {...x}>x</ins>
