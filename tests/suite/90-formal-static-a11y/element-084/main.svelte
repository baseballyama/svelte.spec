<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<track>
<track onclick={f}>
<track onmousedown={f} onkeydown={f}>
<track tabindex="0">
<track tabindex="-1" onclick={f}>
<track tabindex>
<track aria-checked="true">
<track aria-label="l" aria-sort="none">
<track role="presentation" onclick={f}>
<track role="button" onclick={f}>
<track role="listbox">
<track role="gridcell">
<track autofocus>
<track scope="col">
<track accesskey="k">
<track alt="a" title="t">
<track href="/">
<track {...x}>
