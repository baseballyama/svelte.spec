<script>
	let rest = $state.raw({});
	export function spread() {
		rest = { onmouseup: () => console.log('u mouseup') };
	}
</script>

<div data-n="u" onclick={() => console.log('u')} {...rest}>
	<div data-n="v">v</div>
</div>
