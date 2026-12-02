<script>
	let x = $state(false);
	let y = $state(true);

	function foo(node) {
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button onclick={() => (x = !x)}>x</button>
<button onclick={() => (y = !y)}>y</button>

{#if x}
	<div id="yes" out:foo>yes</div>
{:else if y}
	<div id="maybe" out:foo>maybe</div>
{:else}
	<div id="no" out:foo>no</div>
{/if}
