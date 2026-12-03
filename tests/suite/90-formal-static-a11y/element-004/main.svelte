<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<article>x</article>
<article onclick={f}>x</article>
<article onmousedown={f} onkeydown={f}>x</article>
<article tabindex="0">x</article>
<article tabindex="-1" onclick={f}>x</article>
<article tabindex>x</article>
<article aria-checked="true">x</article>
<article aria-label="l" aria-sort="none">x</article>
<article role="presentation" onclick={f}>x</article>
<article role="button" onclick={f}>x</article>
<article role="listbox">x</article>
<article role="gridcell">x</article>
<article autofocus>x</article>
<article scope="col">x</article>
<article accesskey="k">x</article>
<article alt="a" title="t">x</article>
<article href="/">x</article>
<article {...x}>x</article>
