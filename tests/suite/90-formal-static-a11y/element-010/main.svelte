<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<br>
<br onclick={f}>
<br onmousedown={f} onkeydown={f}>
<br tabindex="0">
<br tabindex="-1" onclick={f}>
<br tabindex>
<br aria-checked="true">
<br aria-label="l" aria-sort="none">
<br role="presentation" onclick={f}>
<br role="button" onclick={f}>
<br role="listbox">
<br role="gridcell">
<br autofocus>
<br scope="col">
<br accesskey="k">
<br alt="a" title="t">
<br href="/">
<br {...x}>
