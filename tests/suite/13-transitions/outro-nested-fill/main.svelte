<script>
	let visible = $state(true);

	function foo(node) {
		return { duration: 200, css: (t) => `opacity: ${t}` };
	}

	function bar(node) {
		return { duration: 100, css: (t) => `left: ${t * 100}px` };
	}
</script>

<button onclick={() => (visible = false)}>hide</button>

{#if visible}
	<span class="outer" out:foo>
		<span class="inner" out:bar>double transition</span>
	</span>
{/if}
