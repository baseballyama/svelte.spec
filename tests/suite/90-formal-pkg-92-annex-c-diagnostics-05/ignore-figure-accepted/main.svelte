<script>
	let { x, tag, C, f } = $props();
</script>

<!-- svelte-ignore a11y_figcaption_index --><figure>x<figcaption>c</figcaption>x</figure>
<!-- svelte-ignore a11y_figcaption_index --><div><figure>x<figcaption>c</figcaption>x</figure></div>
<div><!-- svelte-ignore a11y_figcaption_parent --><figcaption>c</figcaption></div>
<!-- svelte-ignore a11y_figcaption_parent --><div><b></b><figcaption>c</figcaption></div>
