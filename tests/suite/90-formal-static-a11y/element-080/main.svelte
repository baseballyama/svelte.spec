<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<th>x</th>
<th onclick={f}>x</th>
<th onmousedown={f} onkeydown={f}>x</th>
<th tabindex="0">x</th>
<th tabindex="-1" onclick={f}>x</th>
<th tabindex>x</th>
<th aria-checked="true">x</th>
<th aria-label="l" aria-sort="none">x</th>
<th role="presentation" onclick={f}>x</th>
<th role="button" onclick={f}>x</th>
<th role="listbox">x</th>
<th role="gridcell">x</th>
<th autofocus>x</th>
<th scope="col">x</th>
<th accesskey="k">x</th>
<th alt="a" title="t">x</th>
<th href="/">x</th>
<th {...x}>x</th>
