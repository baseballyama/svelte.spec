<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<label>x</label>
<label onclick={f}>x</label>
<label onmousedown={f} onkeydown={f}>x</label>
<label tabindex="0">x</label>
<label tabindex="-1" onclick={f}>x</label>
<label tabindex>x</label>
<label aria-checked="true">x</label>
<label aria-label="l" aria-sort="none">x</label>
<label role="presentation" onclick={f}>x</label>
<label role="button" onclick={f}>x</label>
<label role="listbox">x</label>
<label role="gridcell">x</label>
<label autofocus>x</label>
<label scope="col">x</label>
<label accesskey="k">x</label>
<label alt="a" title="t">x</label>
<label href="/">x</label>
<label {...x}>x</label>
