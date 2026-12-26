<script>
	let { x, tag, C, f } = $props();
</script>

<figure>x<!-- svelte-ignore a11y_figcaption_index --><figcaption>c</figcaption>x</figure>
<figure><!-- svelte-ignore a11y_figcaption_index --><b></b><figcaption>c</figcaption>x</figure>
<!-- svelte-ignore a11y_figcaption_index --><p></p><figure>x<figcaption>c</figcaption>x</figure>
<!-- svelte-ignore a11y_figcaption_parent --><figure>x<figcaption>c</figcaption>x</figure>
<div><!-- svelte-ignore a11y_figcaption_parent --><b></b><figcaption>c</figcaption></div>
