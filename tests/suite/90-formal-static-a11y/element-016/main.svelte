<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<dd>x</dd>
<dd onclick={f}>x</dd>
<dd onmousedown={f} onkeydown={f}>x</dd>
<dd tabindex="0">x</dd>
<dd tabindex="-1" onclick={f}>x</dd>
<dd tabindex>x</dd>
<dd aria-checked="true">x</dd>
<dd aria-label="l" aria-sort="none">x</dd>
<dd role="presentation" onclick={f}>x</dd>
<dd role="button" onclick={f}>x</dd>
<dd role="listbox">x</dd>
<dd role="gridcell">x</dd>
<dd autofocus>x</dd>
<dd scope="col">x</dd>
<dd accesskey="k">x</dd>
<dd alt="a" title="t">x</dd>
<dd href="/">x</dd>
<dd {...x}>x</dd>
