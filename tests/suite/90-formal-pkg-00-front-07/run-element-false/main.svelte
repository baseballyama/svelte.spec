<svelte:options runes={false} />

<script>
	let a = 1;
	let b = 'x';
</script>

<button onclick={() => (a = a + 1)}>x</button>
<button onclick={() => { b += a; a = 5; }}>y</button>
<p>{a}</p>
<div><p>{b + a}</p></div>
<p>{b}</p>
