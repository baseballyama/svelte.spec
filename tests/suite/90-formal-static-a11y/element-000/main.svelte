<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<a>x</a>
<a onclick={f}>x</a>
<a onmousedown={f} onkeydown={f}>x</a>
<a tabindex="0">x</a>
<a tabindex="-1" onclick={f}>x</a>
<a tabindex>x</a>
<a aria-checked="true">x</a>
<a aria-label="l" aria-sort="none">x</a>
<a role="presentation" onclick={f}>x</a>
<a role="button" onclick={f}>x</a>
<a role="listbox">x</a>
<a role="gridcell">x</a>
<a autofocus>x</a>
<a scope="col">x</a>
<a accesskey="k">x</a>
<a alt="a" title="t">x</a>
<a href="/">x</a>
<a {...x}>x</a>
