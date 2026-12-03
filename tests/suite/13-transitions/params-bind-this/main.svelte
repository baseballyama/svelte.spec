<script>
	let show = $state(false);
	/** @type {HTMLElement | undefined} */
	let top = $state();
	/** @type {HTMLElement | undefined} */
	let nav = $state();

	/**
	 * @param {HTMLElement} node
	 * @param {{ el: HTMLElement | undefined, width: number }} params
	 */
	function fly(node, params) {
		console.log(`${node.tagName} ${params.el === node} ${params.width}`);
		return {};
	}
</script>

<button onclick={() => (show = !show)}>toggle</button>

<header transition:fly={{ el: top, width: top.offsetWidth }} bind:this={top}>top</header>

{#if show}
	<!-- ported from svelte/tests/runtime-runes/samples/bind-this-order -->
	<nav transition:fly={{ el: nav, width: nav.offsetWidth }} bind:this={nav}>hello</nav>
{/if}
