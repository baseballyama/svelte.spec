<script>
	let k = $state(1);

	function slow(node) {
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button onclick={() => (k = 2)}>two</button>
<button onclick={() => (k = 1)}>one</button>
<div>{#key k}<p out:slow>{k}</p>{/key}</div>
