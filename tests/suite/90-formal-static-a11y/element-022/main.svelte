<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div>x</div>
<div onclick={f}>x</div>
<div onmousedown={f} onkeydown={f}>x</div>
<div tabindex="0">x</div>
<div tabindex="-1" onclick={f}>x</div>
<div tabindex>x</div>
<div aria-checked="true">x</div>
<div aria-label="l" aria-sort="none">x</div>
<div role="presentation" onclick={f}>x</div>
<div role="button" onclick={f}>x</div>
<div role="listbox">x</div>
<div role="gridcell">x</div>
<div autofocus>x</div>
<div scope="col">x</div>
<div accesskey="k">x</div>
<div alt="a" title="t">x</div>
<div href="/">x</div>
<div {...x}>x</div>
