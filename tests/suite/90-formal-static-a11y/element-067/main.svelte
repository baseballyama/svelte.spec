<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<ruby>x</ruby>
<ruby onclick={f}>x</ruby>
<ruby onmousedown={f} onkeydown={f}>x</ruby>
<ruby tabindex="0">x</ruby>
<ruby tabindex="-1" onclick={f}>x</ruby>
<ruby tabindex>x</ruby>
<ruby aria-checked="true">x</ruby>
<ruby aria-label="l" aria-sort="none">x</ruby>
<ruby role="presentation" onclick={f}>x</ruby>
<ruby role="button" onclick={f}>x</ruby>
<ruby role="listbox">x</ruby>
<ruby role="gridcell">x</ruby>
<ruby autofocus>x</ruby>
<ruby scope="col">x</ruby>
<ruby accesskey="k">x</ruby>
<ruby alt="a" title="t">x</ruby>
<ruby href="/">x</ruby>
<ruby {...x}>x</ruby>
