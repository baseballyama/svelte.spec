<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<section>x</section>
<section onclick={f}>x</section>
<section onmousedown={f} onkeydown={f}>x</section>
<section tabindex="0">x</section>
<section tabindex="-1" onclick={f}>x</section>
<section tabindex>x</section>
<section aria-checked="true">x</section>
<section aria-label="l" aria-sort="none">x</section>
<section role="presentation" onclick={f}>x</section>
<section role="button" onclick={f}>x</section>
<section role="listbox">x</section>
<section role="gridcell">x</section>
<section autofocus>x</section>
<section scope="col">x</section>
<section accesskey="k">x</section>
<section alt="a" title="t">x</section>
<section href="/">x</section>
<section {...x}>x</section>
