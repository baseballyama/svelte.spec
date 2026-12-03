<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<meta>
<meta onclick={f}>
<meta onmousedown={f} onkeydown={f}>
<meta tabindex="0">
<meta tabindex="-1" onclick={f}>
<meta tabindex>
<meta aria-checked="true">
<meta aria-label="l" aria-sort="none">
<meta role="presentation" onclick={f}>
<meta role="button" onclick={f}>
<meta role="listbox">
<meta role="gridcell">
<meta autofocus>
<meta scope="col">
<meta accesskey="k">
<meta alt="a" title="t">
<meta href="/">
<meta {...x}>
