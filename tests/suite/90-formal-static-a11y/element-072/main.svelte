<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<sub>x</sub>
<sub onclick={f}>x</sub>
<sub onmousedown={f} onkeydown={f}>x</sub>
<sub tabindex="0">x</sub>
<sub tabindex="-1" onclick={f}>x</sub>
<sub tabindex>x</sub>
<sub aria-checked="true">x</sub>
<sub aria-label="l" aria-sort="none">x</sub>
<sub role="presentation" onclick={f}>x</sub>
<sub role="button" onclick={f}>x</sub>
<sub role="listbox">x</sub>
<sub role="gridcell">x</sub>
<sub autofocus>x</sub>
<sub scope="col">x</sub>
<sub accesskey="k">x</sub>
<sub alt="a" title="t">x</sub>
<sub href="/">x</sub>
<sub {...x}>x</sub>
