<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<my-element>x</my-element>
<my-element onclick={f}>x</my-element>
<my-element onmousedown={f} onkeydown={f}>x</my-element>
<my-element tabindex="0">x</my-element>
<my-element tabindex="-1" onclick={f}>x</my-element>
<my-element tabindex>x</my-element>
<my-element aria-checked="true">x</my-element>
<my-element aria-label="l" aria-sort="none">x</my-element>
<my-element role="presentation" onclick={f}>x</my-element>
<my-element role="button" onclick={f}>x</my-element>
<my-element role="listbox">x</my-element>
<my-element role="gridcell">x</my-element>
<my-element autofocus>x</my-element>
<my-element scope="col">x</my-element>
<my-element accesskey="k">x</my-element>
<my-element alt="a" title="t">x</my-element>
<my-element href="/">x</my-element>
<my-element {...x}>x</my-element>
