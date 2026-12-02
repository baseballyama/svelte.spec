<script>
	let x = false;
	let y = true;

	function foo(node) {
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button on:click={() => (x = !x)}>x</button>
<button on:click={() => (y = !y)}>y</button>

{#if x}
	{#if y}
		<div transition:foo>local</div>
		<div transition:foo|global>global</div>
	{/if}
{/if}
