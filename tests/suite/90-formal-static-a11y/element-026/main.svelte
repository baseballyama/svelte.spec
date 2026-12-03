<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<embed>
<embed onclick={f}>
<embed onmousedown={f} onkeydown={f}>
<embed tabindex="0">
<embed tabindex="-1" onclick={f}>
<embed tabindex>
<embed aria-checked="true">
<embed aria-label="l" aria-sort="none">
<embed role="presentation" onclick={f}>
<embed role="button" onclick={f}>
<embed role="listbox">
<embed role="gridcell">
<embed autofocus>
<embed scope="col">
<embed accesskey="k">
<embed alt="a" title="t">
<embed href="/">
<embed {...x}>
