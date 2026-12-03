<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<tbody></tbody>
<tbody onclick={f}></tbody>
<tbody onmousedown={f} onkeydown={f}></tbody>
<tbody tabindex="0"></tbody>
<tbody tabindex="-1" onclick={f}></tbody>
<tbody tabindex></tbody>
<tbody aria-checked="true"></tbody>
<tbody aria-label="l" aria-sort="none"></tbody>
<tbody role="presentation" onclick={f}></tbody>
<tbody role="button" onclick={f}></tbody>
<tbody role="listbox"></tbody>
<tbody role="gridcell"></tbody>
<tbody autofocus></tbody>
<tbody scope="col"></tbody>
<tbody accesskey="k"></tbody>
<tbody alt="a" title="t"></tbody>
<tbody href="/"></tbody>
<tbody {...x}></tbody>
