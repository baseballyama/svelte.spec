<script>
	let id = $state(0);
	let rendered = 0;
	function render(key) {
		rendered++;
		return key;
	}
</script>

<button onclick={() => id++}>change</button>
<button onclick={() => console.log(rendered)}>log</button>
<p>{#each ['foo', 'bar'] as key (id + key)}<span>{render(key)}</span>{/each}</p>
