<script>
	let things = ['a', 'b', 'c'];

	function foo(node) {
		return { duration: 400, tick: (t) => (node.dataset.foo = String(t)) };
	}

	function bar(node) {
		return { duration: 400, tick: (t) => (node.dataset.bar = String(t)) };
	}
</script>

<button on:click={() => (things = [])}>clear</button>
<button on:click={() => (things = ['a', 'b', 'c'])}>fill</button>

{#each things as thing}
	<p>{thing}</p>
{:else}
	<div in:foo out:bar>else</div>
{/each}
