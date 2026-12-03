<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<nav>x</nav>
<nav onclick={f}>x</nav>
<nav onmousedown={f} onkeydown={f}>x</nav>
<nav tabindex="0">x</nav>
<nav tabindex="-1" onclick={f}>x</nav>
<nav tabindex>x</nav>
<nav aria-checked="true">x</nav>
<nav aria-label="l" aria-sort="none">x</nav>
<nav role="presentation" onclick={f}>x</nav>
<nav role="button" onclick={f}>x</nav>
<nav role="listbox">x</nav>
<nav role="gridcell">x</nav>
<nav autofocus>x</nav>
<nav scope="col">x</nav>
<nav accesskey="k">x</nav>
<nav alt="a" title="t">x</nav>
<nav href="/">x</nav>
<nav {...x}>x</nav>
