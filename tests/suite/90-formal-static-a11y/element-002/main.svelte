<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<address>x</address>
<address onclick={f}>x</address>
<address onmousedown={f} onkeydown={f}>x</address>
<address tabindex="0">x</address>
<address tabindex="-1" onclick={f}>x</address>
<address tabindex>x</address>
<address aria-checked="true">x</address>
<address aria-label="l" aria-sort="none">x</address>
<address role="presentation" onclick={f}>x</address>
<address role="button" onclick={f}>x</address>
<address role="listbox">x</address>
<address role="gridcell">x</address>
<address autofocus>x</address>
<address scope="col">x</address>
<address accesskey="k">x</address>
<address alt="a" title="t">x</address>
<address href="/">x</address>
<address {...x}>x</address>
