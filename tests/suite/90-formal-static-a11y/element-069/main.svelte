<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<select>x</select>
<select onclick={f}>x</select>
<select onmousedown={f} onkeydown={f}>x</select>
<select tabindex="0">x</select>
<select tabindex="-1" onclick={f}>x</select>
<select tabindex>x</select>
<select aria-checked="true">x</select>
<select aria-label="l" aria-sort="none">x</select>
<select role="presentation" onclick={f}>x</select>
<select role="button" onclick={f}>x</select>
<select role="listbox">x</select>
<select role="gridcell">x</select>
<select autofocus>x</select>
<select scope="col">x</select>
<select accesskey="k">x</select>
<select alt="a" title="t">x</select>
<select href="/">x</select>
<select {...x}>x</select>
