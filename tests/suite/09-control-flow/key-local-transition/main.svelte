<script>
	let x = $state(false);
	let y = $state(1);
	function foo(node) {
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button onclick={() => (x = !x)}>x</button>
<button onclick={() => y++}>y</button>
<div>{#if x}{#key y}<p transition:foo>{y}</p>{/key}{/if}</div>
