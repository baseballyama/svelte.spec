<script>
	let { x, tag, rest, onclick } = $props();
	function f() {}
</script>

<span role="none" onclick={f}></span>
<span role="presentation" onclick={f}></span>
<button role="none" onclick={f}>x</button>
<button role="article" onclick={f}>x</button>
<button role="link" onclick={f}>x</button>
<button role="window" onclick={f}>x</button>
<button role="generic" onclick={f}>x</button>
