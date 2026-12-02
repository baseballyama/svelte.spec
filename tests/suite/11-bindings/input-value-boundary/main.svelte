<script>
	let zero = $state(0);
	let uni = $state('日本語 🎉 é');
	let empty = $state('');
	let v = $state('x');
</script>

<input type="number" bind:value={zero} />
<input bind:value={uni} />
<input bind:value={empty} />
<input bind:value={v} />
<button onclick={() => (v = null)}>null</button>
<button onclick={() => (v = undefined)}>undefined</button>
<button onclick={() => (v = 5)}>number</button>
<output>{typeof v}:{String(v)} {typeof zero}:{zero}</output>
