<script>
	const props = {
		OnClick: () => console.log('OnClick'),
		ONclick: () => console.log('ONclick'),
		oNping: () => console.log('oNping'),
		ONPING: () => console.log('ONPING')
	};
</script>

<div {...props}>x</div>
