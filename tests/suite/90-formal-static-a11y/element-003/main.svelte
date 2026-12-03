<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<area>
<area onclick={f}>
<area onmousedown={f} onkeydown={f}>
<area tabindex="0">
<area tabindex="-1" onclick={f}>
<area tabindex>
<area aria-checked="true">
<area aria-label="l" aria-sort="none">
<area role="presentation" onclick={f}>
<area role="button" onclick={f}>
<area role="listbox">
<area role="gridcell">
<area autofocus>
<area scope="col">
<area accesskey="k">
<area alt="a" title="t">
<area href="/">
<area {...x}>
