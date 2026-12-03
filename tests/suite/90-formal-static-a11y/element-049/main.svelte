<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<link>
<link onclick={f}>
<link onmousedown={f} onkeydown={f}>
<link tabindex="0">
<link tabindex="-1" onclick={f}>
<link tabindex>
<link aria-checked="true">
<link aria-label="l" aria-sort="none">
<link role="presentation" onclick={f}>
<link role="button" onclick={f}>
<link role="listbox">
<link role="gridcell">
<link autofocus>
<link scope="col">
<link accesskey="k">
<link alt="a" title="t">
<link href="/">
<link {...x}>
