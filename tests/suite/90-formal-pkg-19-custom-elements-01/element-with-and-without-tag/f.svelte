<svelte:options customElement="ce-f-p1901-element-with-and-without-tag-f" />

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
