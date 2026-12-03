<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<figcaption>x</figcaption>
<figcaption onclick={f}>x</figcaption>
<figcaption onmousedown={f} onkeydown={f}>x</figcaption>
<figcaption tabindex="0">x</figcaption>
<figcaption tabindex="-1" onclick={f}>x</figcaption>
<figcaption tabindex>x</figcaption>
<figcaption aria-checked="true">x</figcaption>
<figcaption aria-label="l" aria-sort="none">x</figcaption>
<figcaption role="presentation" onclick={f}>x</figcaption>
<figcaption role="button" onclick={f}>x</figcaption>
<figcaption role="listbox">x</figcaption>
<figcaption role="gridcell">x</figcaption>
<figcaption autofocus>x</figcaption>
<figcaption scope="col">x</figcaption>
<figcaption accesskey="k">x</figcaption>
<figcaption alt="a" title="t">x</figcaption>
<figcaption href="/">x</figcaption>
<figcaption {...x}>x</figcaption>
