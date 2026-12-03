<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<table></table>
<table onclick={f}></table>
<table onmousedown={f} onkeydown={f}></table>
<table tabindex="0"></table>
<table tabindex="-1" onclick={f}></table>
<table tabindex></table>
<table aria-checked="true"></table>
<table aria-label="l" aria-sort="none"></table>
<table role="presentation" onclick={f}></table>
<table role="button" onclick={f}></table>
<table role="listbox"></table>
<table role="gridcell"></table>
<table autofocus></table>
<table scope="col"></table>
<table accesskey="k"></table>
<table alt="a" title="t"></table>
<table href="/"></table>
<table {...x}></table>
