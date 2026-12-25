<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<button title="t" tabindex="">x</button>
<button title="t" tabindex=" ">x</button>
<button title="t" tabindex="	
">x</button>
<button title="t" tabindex="0">x</button>
<button title="t" tabindex="-0">x</button>
<button title="t" tabindex="-Infinity">x</button>
<button title="t" tabindex="infinity">x</button>
<button title="t" tabindex="NaN">x</button>
<button title="t" tabindex="-0x1">x</button>
<button title="t" tabindex="1_000">x</button>
<button title="t" tabindex="1n">x</button>
<button title="t" tabindex="1,5">x</button>
<button title="t" tabindex="1 2">x</button>
<button title="t" tabindex="٧">x</button>
<button title="t" tabindex="abc">x</button>
<button title="t" tabindex="true">x</button>
<button title="t" tabindex={1}>x</button>
<button title="t" tabindex={x}>x</button>
<button title="t" tabindex="{1}">x</button>
<button title="t" tabindex="1{x}">x</button>
<button title="t" tab-index="1">x</button>
