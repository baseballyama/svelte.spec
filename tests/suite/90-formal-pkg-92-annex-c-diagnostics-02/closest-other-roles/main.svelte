<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<header role="contentinfo">x</header>
<footer role="banner">x</footer>
<div role="banner contentinfo">x</div>
<svelte:element this={tag} role="banner">x</svelte:element>
<main role="banner">x</main>
