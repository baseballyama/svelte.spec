<script>
	let a = $state('x');
	let b = $state('y');
	let type = $state('text');
	let props = $derived({ type });
</script>

<input bind:value={a} {type} />
<input bind:value={b} {...props} />
<button onclick={() => (type = 'number')}>number</button>
<button onclick={() => (type = 'range')}>range</button>
<button onclick={() => (type = 'text')}>text</button>
<output>{typeof a}:{a} {typeof b}:{b}</output>
