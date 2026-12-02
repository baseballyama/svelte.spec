<script>
	let count = $state();
	const obj = { then: 'not callable' };
</script>

<button onclick={() => (count = 1)}>number</button>
<button onclick={() => (count = null)}>null</button>
<button onclick={() => (count = obj)}>object</button>
<p>{#await count}loading{:then count}{typeof count}:{String(count)}{/await}</p>
