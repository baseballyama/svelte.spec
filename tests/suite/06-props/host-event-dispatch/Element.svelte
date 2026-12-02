<svelte:options customElement="x-props-host-greeting" />

<script>
	function greet(greeting) {
		$host().dispatchEvent(new CustomEvent('greeting', { detail: greeting }));
	}

	function bonjour() {
		const element = $host();
		element.dispatchEvent(new CustomEvent('greeting', { detail: 'bonjour' }));
	}
</script>

<button onclick={() => greet('hello')}>hello</button>
<button onclick={bonjour}>bonjour</button>
