<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
	const onclick = f;
</script>

<svg><a href="#">x</a><g onclick={f}></g><a>x</a><circle role="button" tabindex="-1"></circle><title>t</title></svg>
<math><mi onclick={f}>x</mi><mrow role="presentation"></mrow></math>
