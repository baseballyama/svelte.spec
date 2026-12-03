<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<progress>x</progress>
<progress onclick={f}>x</progress>
<progress onmousedown={f} onkeydown={f}>x</progress>
<progress tabindex="0">x</progress>
<progress tabindex="-1" onclick={f}>x</progress>
<progress tabindex>x</progress>
<progress aria-checked="true">x</progress>
<progress aria-label="l" aria-sort="none">x</progress>
<progress role="presentation" onclick={f}>x</progress>
<progress role="button" onclick={f}>x</progress>
<progress role="listbox">x</progress>
<progress role="gridcell">x</progress>
<progress autofocus>x</progress>
<progress scope="col">x</progress>
<progress accesskey="k">x</progress>
<progress alt="a" title="t">x</progress>
<progress href="/">x</progress>
<progress {...x}>x</progress>
