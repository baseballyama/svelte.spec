<script>
	function handler() {
		console.log('handler');
	}
</script>

<div id="parent" on:click={() => console.log('parent')}>
	<div id="element" on:click|stopImmediatePropagation|self|stopPropagation|stopImmediatePropagation={handler} on:click={() => console.log('later')}><span>child</span></div>
</div>
