<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<span>x</span>
<span onclick={f}>x</span>
<span onmousedown={f} onkeydown={f}>x</span>
<span tabindex="0">x</span>
<span tabindex="-1" onclick={f}>x</span>
<span tabindex>x</span>
<span aria-checked="true">x</span>
<span aria-label="l" aria-sort="none">x</span>
<span role="presentation" onclick={f}>x</span>
<span role="button" onclick={f}>x</span>
<span role="listbox">x</span>
<span role="gridcell">x</span>
<span autofocus>x</span>
<span scope="col">x</span>
<span accesskey="k">x</span>
<span alt="a" title="t">x</span>
<span href="/">x</span>
<span {...x}>x</span>
