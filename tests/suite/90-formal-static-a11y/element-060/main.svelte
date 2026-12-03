<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<ol>x</ol>
<ol onclick={f}>x</ol>
<ol onmousedown={f} onkeydown={f}>x</ol>
<ol tabindex="0">x</ol>
<ol tabindex="-1" onclick={f}>x</ol>
<ol tabindex>x</ol>
<ol aria-checked="true">x</ol>
<ol aria-label="l" aria-sort="none">x</ol>
<ol role="presentation" onclick={f}>x</ol>
<ol role="button" onclick={f}>x</ol>
<ol role="listbox">x</ol>
<ol role="gridcell">x</ol>
<ol autofocus>x</ol>
<ol scope="col">x</ol>
<ol accesskey="k">x</ol>
<ol alt="a" title="t">x</ol>
<ol href="/">x</ol>
<ol {...x}>x</ol>
