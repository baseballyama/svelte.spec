<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<legend>x</legend>
<legend onclick={f}>x</legend>
<legend onmousedown={f} onkeydown={f}>x</legend>
<legend tabindex="0">x</legend>
<legend tabindex="-1" onclick={f}>x</legend>
<legend tabindex>x</legend>
<legend aria-checked="true">x</legend>
<legend aria-label="l" aria-sort="none">x</legend>
<legend role="presentation" onclick={f}>x</legend>
<legend role="button" onclick={f}>x</legend>
<legend role="listbox">x</legend>
<legend role="gridcell">x</legend>
<legend autofocus>x</legend>
<legend scope="col">x</legend>
<legend accesskey="k">x</legend>
<legend alt="a" title="t">x</legend>
<legend href="/">x</legend>
<legend {...x}>x</legend>
