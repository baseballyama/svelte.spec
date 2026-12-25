<script>
	let rest = $state.raw({});
	export function spread() {
		rest = { onkeydown: () => console.log('s keydown') };
	}
</script>

<div data-n="s" {...rest}>
	<div data-n="t">t</div>
</div>
