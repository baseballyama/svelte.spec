<script>
	function make(name) {
		console.log('evaluated', name);
		return () => {};
	}
</script>

<button {...{ title: 't' }} onclick={make('spread')} onping={make('spread ping')}>x</button>
<svelte:element this={'div'} onclick={make('element')} onping={make('element ping')}>y</svelte:element>
