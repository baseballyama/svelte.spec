<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<sup>x</sup>
<sup onclick={f}>x</sup>
<sup onmousedown={f} onkeydown={f}>x</sup>
<sup tabindex="0">x</sup>
<sup tabindex="-1" onclick={f}>x</sup>
<sup tabindex>x</sup>
<sup aria-checked="true">x</sup>
<sup aria-label="l" aria-sort="none">x</sup>
<sup role="presentation" onclick={f}>x</sup>
<sup role="button" onclick={f}>x</sup>
<sup role="listbox">x</sup>
<sup role="gridcell">x</sup>
<sup autofocus>x</sup>
<sup scope="col">x</sup>
<sup accesskey="k">x</sup>
<sup alt="a" title="t">x</sup>
<sup href="/">x</sup>
<sup {...x}>x</sup>
