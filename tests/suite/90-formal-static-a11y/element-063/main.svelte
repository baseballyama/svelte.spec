<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<output>x</output>
<output onclick={f}>x</output>
<output onmousedown={f} onkeydown={f}>x</output>
<output tabindex="0">x</output>
<output tabindex="-1" onclick={f}>x</output>
<output tabindex>x</output>
<output aria-checked="true">x</output>
<output aria-label="l" aria-sort="none">x</output>
<output role="presentation" onclick={f}>x</output>
<output role="button" onclick={f}>x</output>
<output role="listbox">x</output>
<output role="gridcell">x</output>
<output autofocus>x</output>
<output scope="col">x</output>
<output accesskey="k">x</output>
<output alt="a" title="t">x</output>
<output href="/">x</output>
<output {...x}>x</output>
