<script>
	const props = { 'onchange-value': (e) => console.log('event', e.detail), onclick: () => console.log('click') };
</script>

<x-spread-widget {...props}></x-spread-widget>
