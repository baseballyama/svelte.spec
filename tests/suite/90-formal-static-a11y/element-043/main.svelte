<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<input>
<input onclick={f}>
<input onmousedown={f} onkeydown={f}>
<input tabindex="0">
<input tabindex="-1" onclick={f}>
<input tabindex>
<input aria-checked="true">
<input aria-label="l" aria-sort="none">
<input role="presentation" onclick={f}>
<input role="button" onclick={f}>
<input role="listbox">
<input role="gridcell">
<input autofocus>
<input scope="col">
<input accesskey="k">
<input alt="a" title="t">
<input href="/">
<input {...x}>
