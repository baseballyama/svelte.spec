<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<del>x</del>
<del onclick={f}>x</del>
<del onmousedown={f} onkeydown={f}>x</del>
<del tabindex="0">x</del>
<del tabindex="-1" onclick={f}>x</del>
<del tabindex>x</del>
<del aria-checked="true">x</del>
<del aria-label="l" aria-sort="none">x</del>
<del role="presentation" onclick={f}>x</del>
<del role="button" onclick={f}>x</del>
<del role="listbox">x</del>
<del role="gridcell">x</del>
<del autofocus>x</del>
<del scope="col">x</del>
<del accesskey="k">x</del>
<del alt="a" title="t">x</del>
<del href="/">x</del>
<del {...x}>x</del>
