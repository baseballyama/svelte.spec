<script>
	let v = $state(['a', 'c']);
	let items = $state(['a', 'b']);
</script>

<button onclick={() => (v = ['b'])}>v</button>
<button onclick={() => (v = [])}>e</button>
<button onclick={() => (v = ['b', 'c'])}>bc</button>
<button onclick={() => items.push('c')}>o</button>
<select multiple value={v}>{#each items as item}<option>{item}</option>{/each}</select>
