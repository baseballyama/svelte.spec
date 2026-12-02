<script>
	let a = $state(true);
	function slow(node) {
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button onclick={() => (a = !a)}>toggle</button>
<div>{#if a}<p out:slow>a</p>{:else}<p>b</p>{/if}</div>
