<script>
	function action(node) {
		console.log('action ' + (node === document.body));
		return { destroy: () => console.log('destroy') };
	}
	function attachment(node) {
		console.log('attach ' + (node === document.body));
		return () => console.log('cleanup');
	}
</script>

<svelte:body onmouseenter={() => console.log('enter')} use:action {@attach attachment} />
