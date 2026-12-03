<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<aside>x</aside>
<aside onclick={f}>x</aside>
<aside onmousedown={f} onkeydown={f}>x</aside>
<aside tabindex="0">x</aside>
<aside tabindex="-1" onclick={f}>x</aside>
<aside tabindex>x</aside>
<aside aria-checked="true">x</aside>
<aside aria-label="l" aria-sort="none">x</aside>
<aside role="presentation" onclick={f}>x</aside>
<aside role="button" onclick={f}>x</aside>
<aside role="listbox">x</aside>
<aside role="gridcell">x</aside>
<aside autofocus>x</aside>
<aside scope="col">x</aside>
<aside accesskey="k">x</aside>
<aside alt="a" title="t">x</aside>
<aside href="/">x</aside>
<aside {...x}>x</aside>
