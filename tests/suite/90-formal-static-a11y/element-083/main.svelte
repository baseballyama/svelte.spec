<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<tr></tr>
<tr onclick={f}></tr>
<tr onmousedown={f} onkeydown={f}></tr>
<tr tabindex="0"></tr>
<tr tabindex="-1" onclick={f}></tr>
<tr tabindex></tr>
<tr aria-checked="true"></tr>
<tr aria-label="l" aria-sort="none"></tr>
<tr role="presentation" onclick={f}></tr>
<tr role="button" onclick={f}></tr>
<tr role="listbox"></tr>
<tr role="gridcell"></tr>
<tr autofocus></tr>
<tr scope="col"></tr>
<tr accesskey="k"></tr>
<tr alt="a" title="t"></tr>
<tr href="/"></tr>
<tr {...x}></tr>
