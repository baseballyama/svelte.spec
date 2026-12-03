<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<caption>x</caption>
<caption onclick={f}>x</caption>
<caption onmousedown={f} onkeydown={f}>x</caption>
<caption tabindex="0">x</caption>
<caption tabindex="-1" onclick={f}>x</caption>
<caption tabindex>x</caption>
<caption aria-checked="true">x</caption>
<caption aria-label="l" aria-sort="none">x</caption>
<caption role="presentation" onclick={f}>x</caption>
<caption role="button" onclick={f}>x</caption>
<caption role="listbox">x</caption>
<caption role="gridcell">x</caption>
<caption autofocus>x</caption>
<caption scope="col">x</caption>
<caption accesskey="k">x</caption>
<caption alt="a" title="t">x</caption>
<caption href="/">x</caption>
<caption {...x}>x</caption>
