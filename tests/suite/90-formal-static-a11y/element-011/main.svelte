<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<button>x</button>
<button onclick={f}>x</button>
<button onmousedown={f} onkeydown={f}>x</button>
<button tabindex="0">x</button>
<button tabindex="-1" onclick={f}>x</button>
<button tabindex>x</button>
<button aria-checked="true">x</button>
<button aria-label="l" aria-sort="none">x</button>
<button role="presentation" onclick={f}>x</button>
<button role="button" onclick={f}>x</button>
<button role="listbox">x</button>
<button role="gridcell">x</button>
<button autofocus>x</button>
<button scope="col">x</button>
<button accesskey="k">x</button>
<button alt="a" title="t">x</button>
<button href="/">x</button>
<button {...x}>x</button>
