<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<figure>x</figure>
<figure onclick={f}>x</figure>
<figure onmousedown={f} onkeydown={f}>x</figure>
<figure tabindex="0">x</figure>
<figure tabindex="-1" onclick={f}>x</figure>
<figure tabindex>x</figure>
<figure aria-checked="true">x</figure>
<figure aria-label="l" aria-sort="none">x</figure>
<figure role="presentation" onclick={f}>x</figure>
<figure role="button" onclick={f}>x</figure>
<figure role="listbox">x</figure>
<figure role="gridcell">x</figure>
<figure autofocus>x</figure>
<figure scope="col">x</figure>
<figure accesskey="k">x</figure>
<figure alt="a" title="t">x</figure>
<figure href="/">x</figure>
<figure {...x}>x</figure>
