<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<canvas>x</canvas>
<canvas onclick={f}>x</canvas>
<canvas onmousedown={f} onkeydown={f}>x</canvas>
<canvas tabindex="0">x</canvas>
<canvas tabindex="-1" onclick={f}>x</canvas>
<canvas tabindex>x</canvas>
<canvas aria-checked="true">x</canvas>
<canvas aria-label="l" aria-sort="none">x</canvas>
<canvas role="presentation" onclick={f}>x</canvas>
<canvas role="button" onclick={f}>x</canvas>
<canvas role="listbox">x</canvas>
<canvas role="gridcell">x</canvas>
<canvas autofocus>x</canvas>
<canvas scope="col">x</canvas>
<canvas accesskey="k">x</canvas>
<canvas alt="a" title="t">x</canvas>
<canvas href="/">x</canvas>
<canvas {...x}>x</canvas>
