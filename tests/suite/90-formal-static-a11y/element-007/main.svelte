<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<blink>x</blink>
<blink onclick={f}>x</blink>
<blink onmousedown={f} onkeydown={f}>x</blink>
<blink tabindex="0">x</blink>
<blink tabindex="-1" onclick={f}>x</blink>
<blink tabindex>x</blink>
<blink aria-checked="true">x</blink>
<blink aria-label="l" aria-sort="none">x</blink>
<blink role="presentation" onclick={f}>x</blink>
<blink role="button" onclick={f}>x</blink>
<blink role="listbox">x</blink>
<blink role="gridcell">x</blink>
<blink autofocus>x</blink>
<blink scope="col">x</blink>
<blink accesskey="k">x</blink>
<blink alt="a" title="t">x</blink>
<blink href="/">x</blink>
<blink {...x}>x</blink>
