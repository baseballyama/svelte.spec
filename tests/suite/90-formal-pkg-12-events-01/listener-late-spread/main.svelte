<script>
	let rest = $state.raw({});
	export function spread() {
		rest = { onchange: () => console.log('s change') };
	}
</script>

<div data-n="s" {...rest}>
	<div data-n="t">t</div>
</div>
