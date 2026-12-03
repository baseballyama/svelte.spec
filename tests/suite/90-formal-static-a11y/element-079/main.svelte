<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<tfoot></tfoot>
<tfoot onclick={f}></tfoot>
<tfoot onmousedown={f} onkeydown={f}></tfoot>
<tfoot tabindex="0"></tfoot>
<tfoot tabindex="-1" onclick={f}></tfoot>
<tfoot tabindex></tfoot>
<tfoot aria-checked="true"></tfoot>
<tfoot aria-label="l" aria-sort="none"></tfoot>
<tfoot role="presentation" onclick={f}></tfoot>
<tfoot role="button" onclick={f}></tfoot>
<tfoot role="listbox"></tfoot>
<tfoot role="gridcell"></tfoot>
<tfoot autofocus></tfoot>
<tfoot scope="col"></tfoot>
<tfoot accesskey="k"></tfoot>
<tfoot alt="a" title="t"></tfoot>
<tfoot href="/"></tfoot>
<tfoot {...x}></tfoot>
