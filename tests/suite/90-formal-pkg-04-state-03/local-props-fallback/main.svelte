<script>
	let v = $state(0);
	let r = $state.raw({});
	let { a = v, b = [r], c: d = `${v}`, e = $bindable(v) } = $props();
</script>

{a}{b}{d}{e}
