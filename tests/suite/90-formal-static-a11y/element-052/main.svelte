<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<marquee>x</marquee>
<marquee onclick={f}>x</marquee>
<marquee onmousedown={f} onkeydown={f}>x</marquee>
<marquee tabindex="0">x</marquee>
<marquee tabindex="-1" onclick={f}>x</marquee>
<marquee tabindex>x</marquee>
<marquee aria-checked="true">x</marquee>
<marquee aria-label="l" aria-sort="none">x</marquee>
<marquee role="presentation" onclick={f}>x</marquee>
<marquee role="button" onclick={f}>x</marquee>
<marquee role="listbox">x</marquee>
<marquee role="gridcell">x</marquee>
<marquee autofocus>x</marquee>
<marquee scope="col">x</marquee>
<marquee accesskey="k">x</marquee>
<marquee alt="a" title="t">x</marquee>
<marquee href="/">x</marquee>
<marquee {...x}>x</marquee>
