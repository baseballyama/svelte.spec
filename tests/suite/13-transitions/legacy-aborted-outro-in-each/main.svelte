<script>
	const all = ['one', 'two', 'three'];
	let things = all;

	function foo(node, params) {
		return { delay: params.delay, duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button on:click={() => (things = [])}>clear</button>
<button on:click={() => (things = all)}>restore</button>

{#each things as thing, i}
	<span out:foo={{ delay: i * 50 }}>{thing}</span>
{/each}
