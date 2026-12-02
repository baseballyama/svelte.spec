<script>
	let a = null;
	function nothing() {}
	class Thing {}
</script>

<button id="assign" onclick={(a = null)}>assign</button>
<button id="seq-effect" onclick={(nothing(), undefined)}>seq effect</button>
<button id="seq-pure" onclick={(0, undefined)}>seq pure</button>
<button id="call" onclick={nothing()}>call</button>
<button id="null" onclick={null}>null</button>
<button id="cond" onclick={a ? nothing : null}>cond</button>
