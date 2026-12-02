<script>
	let visible = false;
	let fooText;
	let barText;

	function foo(node, { duration = 100 }) {
		fooText = node.textContent;
		return () => {
			console.log(`foo sees ${barText}`);
			return { duration, tick: (t) => (node.dataset.t = String(t)) };
		};
	}

	function bar(node, { duration = 100 }) {
		barText = node.textContent;
		return () => {
			console.log(`bar sees ${fooText}`);
			return { duration, tick: (t) => (node.dataset.t = String(t)) };
		};
	}
</script>

<button on:click={() => (visible = !visible)}>toggle</button>

{#if visible}
	<div class="a" transition:foo>a</div>
{:else}
	<div class="b" in:foo out:bar>b</div>
{/if}
