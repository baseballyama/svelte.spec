<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<main>x</main>
<main onclick={f}>x</main>
<main onmousedown={f} onkeydown={f}>x</main>
<main tabindex="0">x</main>
<main tabindex="-1" onclick={f}>x</main>
<main tabindex>x</main>
<main aria-checked="true">x</main>
<main aria-label="l" aria-sort="none">x</main>
<main role="presentation" onclick={f}>x</main>
<main role="button" onclick={f}>x</main>
<main role="listbox">x</main>
<main role="gridcell">x</main>
<main autofocus>x</main>
<main scope="col">x</main>
<main accesskey="k">x</main>
<main alt="a" title="t">x</main>
<main href="/">x</main>
<main {...x}>x</main>
