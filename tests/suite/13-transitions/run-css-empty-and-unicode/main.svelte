<script>
	let visible = $state(false);

	function empty(node) {
		return { duration: 100, css: () => '' };
	}

	function unicode(node) {
		return { duration: 100, css: (t) => `font-family: Ünïcödé; opacity: ${t}` };
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<p in:empty onintroend={() => console.log('empty introend')}></p>
	<span in:unicode></span>
{/if}
