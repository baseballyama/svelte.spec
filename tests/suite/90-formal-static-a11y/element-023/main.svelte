<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<dl>x</dl>
<dl onclick={f}>x</dl>
<dl onmousedown={f} onkeydown={f}>x</dl>
<dl tabindex="0">x</dl>
<dl tabindex="-1" onclick={f}>x</dl>
<dl tabindex>x</dl>
<dl aria-checked="true">x</dl>
<dl aria-label="l" aria-sort="none">x</dl>
<dl role="presentation" onclick={f}>x</dl>
<dl role="button" onclick={f}>x</dl>
<dl role="listbox">x</dl>
<dl role="gridcell">x</dl>
<dl autofocus>x</dl>
<dl scope="col">x</dl>
<dl accesskey="k">x</dl>
<dl alt="a" title="t">x</dl>
<dl href="/">x</dl>
<dl {...x}>x</dl>
