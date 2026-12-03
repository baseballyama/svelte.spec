<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<menu>x</menu>
<menu onclick={f}>x</menu>
<menu onmousedown={f} onkeydown={f}>x</menu>
<menu tabindex="0">x</menu>
<menu tabindex="-1" onclick={f}>x</menu>
<menu tabindex>x</menu>
<menu aria-checked="true">x</menu>
<menu aria-label="l" aria-sort="none">x</menu>
<menu role="presentation" onclick={f}>x</menu>
<menu role="button" onclick={f}>x</menu>
<menu role="listbox">x</menu>
<menu role="gridcell">x</menu>
<menu autofocus>x</menu>
<menu scope="col">x</menu>
<menu accesskey="k">x</menu>
<menu alt="a" title="t">x</menu>
<menu href="/">x</menu>
<menu {...x}>x</menu>
