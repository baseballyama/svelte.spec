<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<datalist>x</datalist>
<datalist onclick={f}>x</datalist>
<datalist onmousedown={f} onkeydown={f}>x</datalist>
<datalist tabindex="0">x</datalist>
<datalist tabindex="-1" onclick={f}>x</datalist>
<datalist tabindex>x</datalist>
<datalist aria-checked="true">x</datalist>
<datalist aria-label="l" aria-sort="none">x</datalist>
<datalist role="presentation" onclick={f}>x</datalist>
<datalist role="button" onclick={f}>x</datalist>
<datalist role="listbox">x</datalist>
<datalist role="gridcell">x</datalist>
<datalist autofocus>x</datalist>
<datalist scope="col">x</datalist>
<datalist accesskey="k">x</datalist>
<datalist alt="a" title="t">x</datalist>
<datalist href="/">x</datalist>
<datalist {...x}>x</datalist>
