<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<strong>x</strong>
<strong onclick={f}>x</strong>
<strong onmousedown={f} onkeydown={f}>x</strong>
<strong tabindex="0">x</strong>
<strong tabindex="-1" onclick={f}>x</strong>
<strong tabindex>x</strong>
<strong aria-checked="true">x</strong>
<strong aria-label="l" aria-sort="none">x</strong>
<strong role="presentation" onclick={f}>x</strong>
<strong role="button" onclick={f}>x</strong>
<strong role="listbox">x</strong>
<strong role="gridcell">x</strong>
<strong autofocus>x</strong>
<strong scope="col">x</strong>
<strong accesskey="k">x</strong>
<strong alt="a" title="t">x</strong>
<strong href="/">x</strong>
<strong {...x}>x</strong>
