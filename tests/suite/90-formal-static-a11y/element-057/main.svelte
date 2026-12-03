<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<meter>x</meter>
<meter onclick={f}>x</meter>
<meter onmousedown={f} onkeydown={f}>x</meter>
<meter tabindex="0">x</meter>
<meter tabindex="-1" onclick={f}>x</meter>
<meter tabindex>x</meter>
<meter aria-checked="true">x</meter>
<meter aria-label="l" aria-sort="none">x</meter>
<meter role="presentation" onclick={f}>x</meter>
<meter role="button" onclick={f}>x</meter>
<meter role="listbox">x</meter>
<meter role="gridcell">x</meter>
<meter autofocus>x</meter>
<meter scope="col">x</meter>
<meter accesskey="k">x</meter>
<meter alt="a" title="t">x</meter>
<meter href="/">x</meter>
<meter {...x}>x</meter>
