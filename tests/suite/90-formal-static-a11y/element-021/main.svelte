<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<dir>x</dir>
<dir onclick={f}>x</dir>
<dir onmousedown={f} onkeydown={f}>x</dir>
<dir tabindex="0">x</dir>
<dir tabindex="-1" onclick={f}>x</dir>
<dir tabindex>x</dir>
<dir aria-checked="true">x</dir>
<dir aria-label="l" aria-sort="none">x</dir>
<dir role="presentation" onclick={f}>x</dir>
<dir role="button" onclick={f}>x</dir>
<dir role="listbox">x</dir>
<dir role="gridcell">x</dir>
<dir autofocus>x</dir>
<dir scope="col">x</dir>
<dir accesskey="k">x</dir>
<dir alt="a" title="t">x</dir>
<dir href="/">x</dir>
<dir {...x}>x</dir>
