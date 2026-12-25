<script>
	function f() {
		s = null;
	}
</script>

{#snippet s()}{/snippet}
{#if true}{#snippet t()}{/snippet}<button onclick={() => { s = t = null; [s, ...t] = []; }}>x</button>
{/if}
