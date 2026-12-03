<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<hr>
<hr onclick={f}>
<hr onmousedown={f} onkeydown={f}>
<hr tabindex="0">
<hr tabindex="-1" onclick={f}>
<hr tabindex>
<hr aria-checked="true">
<hr aria-label="l" aria-sort="none">
<hr role="presentation" onclick={f}>
<hr role="button" onclick={f}>
<hr role="listbox">
<hr role="gridcell">
<hr autofocus>
<hr scope="col">
<hr accesskey="k">
<hr alt="a" title="t">
<hr href="/">
<hr {...x}>
