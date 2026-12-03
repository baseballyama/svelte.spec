<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<audio>x</audio>
<audio onclick={f}>x</audio>
<audio onmousedown={f} onkeydown={f}>x</audio>
<audio tabindex="0">x</audio>
<audio tabindex="-1" onclick={f}>x</audio>
<audio tabindex>x</audio>
<audio aria-checked="true">x</audio>
<audio aria-label="l" aria-sort="none">x</audio>
<audio role="presentation" onclick={f}>x</audio>
<audio role="button" onclick={f}>x</audio>
<audio role="listbox">x</audio>
<audio role="gridcell">x</audio>
<audio autofocus>x</audio>
<audio scope="col">x</audio>
<audio accesskey="k">x</audio>
<audio alt="a" title="t">x</audio>
<audio href="/">x</audio>
<audio {...x}>x</audio>
