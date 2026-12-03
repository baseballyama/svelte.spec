<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<img>
<img onclick={f}>
<img onmousedown={f} onkeydown={f}>
<img tabindex="0">
<img tabindex="-1" onclick={f}>
<img tabindex>
<img aria-checked="true">
<img aria-label="l" aria-sort="none">
<img role="presentation" onclick={f}>
<img role="button" onclick={f}>
<img role="listbox">
<img role="gridcell">
<img autofocus>
<img scope="col">
<img accesskey="k">
<img alt="a" title="t">
<img href="/">
<img {...x}>
