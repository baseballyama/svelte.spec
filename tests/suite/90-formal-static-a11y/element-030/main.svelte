<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<footer>x</footer>
<footer onclick={f}>x</footer>
<footer onmousedown={f} onkeydown={f}>x</footer>
<footer tabindex="0">x</footer>
<footer tabindex="-1" onclick={f}>x</footer>
<footer tabindex>x</footer>
<footer aria-checked="true">x</footer>
<footer aria-label="l" aria-sort="none">x</footer>
<footer role="presentation" onclick={f}>x</footer>
<footer role="button" onclick={f}>x</footer>
<footer role="listbox">x</footer>
<footer role="gridcell">x</footer>
<footer autofocus>x</footer>
<footer scope="col">x</footer>
<footer accesskey="k">x</footer>
<footer alt="a" title="t">x</footer>
<footer href="/">x</footer>
<footer {...x}>x</footer>
