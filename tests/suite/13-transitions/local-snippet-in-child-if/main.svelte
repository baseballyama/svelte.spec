<script>
	import Container from './Container.svelte';

	function fade(node) {
		return { duration: 100, css: (t) => `opacity: ${t}` };
	}
</script>

<Container>
	<p transition:fade>hello</p>
</Container>
