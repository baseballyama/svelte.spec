<script>
	let tag = $state('b');

	function t() {
		return { duration: 100 };
	}

	const log = (e) => console.log(e.type + ' ' + e.target.tagName.toLowerCase());
</script>

<button onclick={() => (tag = null)}>null</button>
<button onclick={() => (tag = 'i')}>i</button>
<button onclick={() => (tag = 'b')}>b</button>

<section>
	<svelte:element this={tag} transition:t onintrostart={log} onoutrostart={log} onoutroend={log}></svelte:element>
</section>
