<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<math>x</math>
<math onclick={f}>x</math>
<math onmousedown={f} onkeydown={f}>x</math>
<math tabindex="0">x</math>
<math tabindex="-1" onclick={f}>x</math>
<math tabindex>x</math>
<math aria-checked="true">x</math>
<math aria-label="l" aria-sort="none">x</math>
<math role="presentation" onclick={f}>x</math>
<math role="button" onclick={f}>x</math>
<math role="listbox">x</math>
<math role="gridcell">x</math>
<math autofocus>x</math>
<math scope="col">x</math>
<math accesskey="k">x</math>
<math alt="a" title="t">x</math>
<math href="/">x</math>
<math {...x}>x</math>
