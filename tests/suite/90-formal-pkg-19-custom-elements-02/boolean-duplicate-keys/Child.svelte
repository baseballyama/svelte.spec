<svelte:options customElement={{ tag: 'ce-f-p1902-duplicate', props: { a: { type: 'String' }, b: {}, a: {}, b: { type: 'String' }, c: {}, c: {} } }} />

<script>
	let { ...rest } = $props();
	let a = false, b = false, c = false;
</script>

<p>{[].map((v) => typeof v + ':' + v).join()}</p><q>{['a','b','c'].map((k) => typeof rest[k] + ':' + rest[k]).join()}</q>
