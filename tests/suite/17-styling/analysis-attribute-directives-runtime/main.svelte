<script>
	let v = $state('');
	let open = $state(false);
	let italic = $state(false);
</script>

<button onclick={() => { open = true; italic = true; }}>toggle</button>
<input bind:value={v} />
<details bind:open>d</details>
<p style:font-style={italic ? 'italic' : null}>x</p>

<style>
	input[value="a"] { color: red; }
	details[open] { color: red; }
	p[style] { color: red; }
</style>
