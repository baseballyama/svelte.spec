<script>
	let counts = { a: 0 };
	let other = { label: 'x' };
	$: console.log('other', other.label);
</script>

<button on:click={() => counts.a++}>inc</button>
<button on:click={() => (counts.a += 10)}>add</button>
<p>{counts.a}</p>
