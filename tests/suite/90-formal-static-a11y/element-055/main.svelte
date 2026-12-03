<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<menuitem>x</menuitem>
<menuitem onclick={f}>x</menuitem>
<menuitem onmousedown={f} onkeydown={f}>x</menuitem>
<menuitem tabindex="0">x</menuitem>
<menuitem tabindex="-1" onclick={f}>x</menuitem>
<menuitem tabindex>x</menuitem>
<menuitem aria-checked="true">x</menuitem>
<menuitem aria-label="l" aria-sort="none">x</menuitem>
<menuitem role="presentation" onclick={f}>x</menuitem>
<menuitem role="button" onclick={f}>x</menuitem>
<menuitem role="listbox">x</menuitem>
<menuitem role="gridcell">x</menuitem>
<menuitem autofocus>x</menuitem>
<menuitem scope="col">x</menuitem>
<menuitem accesskey="k">x</menuitem>
<menuitem alt="a" title="t">x</menuitem>
<menuitem href="/">x</menuitem>
<menuitem {...x}>x</menuitem>
