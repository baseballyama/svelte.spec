<script>
	let visible = $state(true);

	function grow(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}

	function shrink(node) {
		return { duration: 100, css: (t) => `opacity: ${t}`, tick: (t, u) => console.log(`out ${t} ${u}`) };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:grow out:shrink></p>
{/if}
