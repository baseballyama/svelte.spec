<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<thead></thead>
<thead onclick={f}></thead>
<thead onmousedown={f} onkeydown={f}></thead>
<thead tabindex="0"></thead>
<thead tabindex="-1" onclick={f}></thead>
<thead tabindex></thead>
<thead aria-checked="true"></thead>
<thead aria-label="l" aria-sort="none"></thead>
<thead role="presentation" onclick={f}></thead>
<thead role="button" onclick={f}></thead>
<thead role="listbox"></thead>
<thead role="gridcell"></thead>
<thead autofocus></thead>
<thead scope="col"></thead>
<thead accesskey="k"></thead>
<thead alt="a" title="t"></thead>
<thead href="/"></thead>
<thead {...x}></thead>
