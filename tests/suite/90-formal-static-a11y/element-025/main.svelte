<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<em>x</em>
<em onclick={f}>x</em>
<em onmousedown={f} onkeydown={f}>x</em>
<em tabindex="0">x</em>
<em tabindex="-1" onclick={f}>x</em>
<em tabindex>x</em>
<em aria-checked="true">x</em>
<em aria-label="l" aria-sort="none">x</em>
<em role="presentation" onclick={f}>x</em>
<em role="button" onclick={f}>x</em>
<em role="listbox">x</em>
<em role="gridcell">x</em>
<em autofocus>x</em>
<em scope="col">x</em>
<em accesskey="k">x</em>
<em alt="a" title="t">x</em>
<em href="/">x</em>
<em {...x}>x</em>
