<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<mark>x</mark>
<mark onclick={f}>x</mark>
<mark onmousedown={f} onkeydown={f}>x</mark>
<mark tabindex="0">x</mark>
<mark tabindex="-1" onclick={f}>x</mark>
<mark tabindex>x</mark>
<mark aria-checked="true">x</mark>
<mark aria-label="l" aria-sort="none">x</mark>
<mark role="presentation" onclick={f}>x</mark>
<mark role="button" onclick={f}>x</mark>
<mark role="listbox">x</mark>
<mark role="gridcell">x</mark>
<mark autofocus>x</mark>
<mark scope="col">x</mark>
<mark accesskey="k">x</mark>
<mark alt="a" title="t">x</mark>
<mark href="/">x</mark>
<mark {...x}>x</mark>
