<script lang="ts">
	let show = $state(true);

	function fade(_node: Element, { delay = 0, duration = 400 } = {}) {
		return { delay, duration, css: (t: number) => `opacity: ${t}` };
	}

	function instant_tick(node: HTMLElement) {
		return { duration: 0, tick: (t: number) => (node.dataset.t = String(t)) };
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>

<output>
	{#if show}
		<p out:fade={{ duration: 1000 }}>fade</p>
		<p out:fade={{ duration: 0 }}>immediate</p>
		<p out:fade={{ delay: 100, duration: 0 }}>delayed</p>
		<p out:instant_tick>tick</p>
	{/if}
</output>
