<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<abbr>x</abbr>
<abbr onclick={f}>x</abbr>
<abbr onmousedown={f} onkeydown={f}>x</abbr>
<abbr tabindex="0">x</abbr>
<abbr tabindex="-1" onclick={f}>x</abbr>
<abbr tabindex>x</abbr>
<abbr aria-checked="true">x</abbr>
<abbr aria-label="l" aria-sort="none">x</abbr>
<abbr role="presentation" onclick={f}>x</abbr>
<abbr role="button" onclick={f}>x</abbr>
<abbr role="listbox">x</abbr>
<abbr role="gridcell">x</abbr>
<abbr autofocus>x</abbr>
<abbr scope="col">x</abbr>
<abbr accesskey="k">x</abbr>
<abbr alt="a" title="t">x</abbr>
<abbr href="/">x</abbr>
<abbr {...x}>x</abbr>
