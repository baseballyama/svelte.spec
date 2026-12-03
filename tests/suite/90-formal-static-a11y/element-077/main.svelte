<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<td>x</td>
<td onclick={f}>x</td>
<td onmousedown={f} onkeydown={f}>x</td>
<td tabindex="0">x</td>
<td tabindex="-1" onclick={f}>x</td>
<td tabindex>x</td>
<td aria-checked="true">x</td>
<td aria-label="l" aria-sort="none">x</td>
<td role="presentation" onclick={f}>x</td>
<td role="button" onclick={f}>x</td>
<td role="listbox">x</td>
<td role="gridcell">x</td>
<td autofocus>x</td>
<td scope="col">x</td>
<td accesskey="k">x</td>
<td alt="a" title="t">x</td>
<td href="/">x</td>
<td {...x}>x</td>
