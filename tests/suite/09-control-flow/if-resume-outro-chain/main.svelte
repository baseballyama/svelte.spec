<script>
	let n = $state(0);
	function slow(node) {
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button onclick={() => (n = 1)}>one</button>
<button onclick={() => (n = 0)}>zero</button>
<div>{#if n === 0}<p out:slow>zero</p>{:else if n === 1}<p out:slow>one</p>{/if}</div>
