<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<time>x</time>
<time onclick={f}>x</time>
<time onmousedown={f} onkeydown={f}>x</time>
<time tabindex="0">x</time>
<time tabindex="-1" onclick={f}>x</time>
<time tabindex>x</time>
<time aria-checked="true">x</time>
<time aria-label="l" aria-sort="none">x</time>
<time role="presentation" onclick={f}>x</time>
<time role="button" onclick={f}>x</time>
<time role="listbox">x</time>
<time role="gridcell">x</time>
<time autofocus>x</time>
<time scope="col">x</time>
<time accesskey="k">x</time>
<time alt="a" title="t">x</time>
<time href="/">x</time>
<time {...x}>x</time>
