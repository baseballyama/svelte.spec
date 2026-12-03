<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<dt>x</dt>
<dt onclick={f}>x</dt>
<dt onmousedown={f} onkeydown={f}>x</dt>
<dt tabindex="0">x</dt>
<dt tabindex="-1" onclick={f}>x</dt>
<dt tabindex>x</dt>
<dt aria-checked="true">x</dt>
<dt aria-label="l" aria-sort="none">x</dt>
<dt role="presentation" onclick={f}>x</dt>
<dt role="button" onclick={f}>x</dt>
<dt role="listbox">x</dt>
<dt role="gridcell">x</dt>
<dt autofocus>x</dt>
<dt scope="col">x</dt>
<dt accesskey="k">x</dt>
<dt alt="a" title="t">x</dt>
<dt href="/">x</dt>
<dt {...x}>x</dt>
