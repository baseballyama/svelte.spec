<svelte:options customElement={{ tag: 'ce-f-p1902-fallbacks', props: { off: {}, on: {}, text: {}, zero: {}, not: {}, none: {}, empty: {}, key: {}, typed: { type: 'String' } } }} />

<script>
	let {
		off = false, on = $bindable(true), text = 'true', zero = 0, not = !1, none, empty = $bindable(),
		key: other = false, typed = true, ...rest
	} = $props();
</script>

<p>{[off, on, text, zero, not, none, empty, other, typed].map((v) => typeof v + ':' + v).join()}</p><q>{[].map((k) => typeof rest[k] + ':' + rest[k]).join()}</q>
