<script>
	let selected = $state('b');
	let value = $state('a');
</script>

<select bind:value={selected}><option {value}>x</option><option value="c">y</option></select>
<button onclick={() => (value = 'b')}>change</button>
<output>{selected}</output>
