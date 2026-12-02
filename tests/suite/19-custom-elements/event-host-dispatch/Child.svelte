<svelte:options customElement="ce-t-host-dispatch" />

<script>
	function greet(greeting) {
		$host().dispatchEvent(new CustomEvent('greeting', { detail: greeting }));
	}

	function bonjour() {
		const element = $host();
		element.dispatchEvent(new CustomEvent('greeting', { detail: 'bonjour' }));
	}
</script>

<button onclick={() => greet('hello')}>say hello</button>
<button onclick={bonjour}>say bonjour</button>
