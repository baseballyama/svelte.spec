<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<video>x</video>
<video onclick={f}>x</video>
<video onmousedown={f} onkeydown={f}>x</video>
<video tabindex="0">x</video>
<video tabindex="-1" onclick={f}>x</video>
<video tabindex>x</video>
<video aria-checked="true">x</video>
<video aria-label="l" aria-sort="none">x</video>
<video role="presentation" onclick={f}>x</video>
<video role="button" onclick={f}>x</video>
<video role="listbox">x</video>
<video role="gridcell">x</video>
<video autofocus>x</video>
<video scope="col">x</video>
<video accesskey="k">x</video>
<video alt="a" title="t">x</video>
<video href="/">x</video>
<video {...x}>x</video>
