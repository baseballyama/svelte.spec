<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<summary>x</summary>
<summary onclick={f}>x</summary>
<summary onmousedown={f} onkeydown={f}>x</summary>
<summary tabindex="0">x</summary>
<summary tabindex="-1" onclick={f}>x</summary>
<summary tabindex>x</summary>
<summary aria-checked="true">x</summary>
<summary aria-label="l" aria-sort="none">x</summary>
<summary role="presentation" onclick={f}>x</summary>
<summary role="button" onclick={f}>x</summary>
<summary role="listbox">x</summary>
<summary role="gridcell">x</summary>
<summary autofocus>x</summary>
<summary scope="col">x</summary>
<summary accesskey="k">x</summary>
<summary alt="a" title="t">x</summary>
<summary href="/">x</summary>
<summary {...x}>x</summary>
