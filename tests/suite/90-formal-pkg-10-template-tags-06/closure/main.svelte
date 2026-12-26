<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let a = $state(1);
	let xs = $state([1, 2]);
</script>

{#each xs as x, i}{@const c = x * 10 + a}{#if c}{@const d = c + 1}{let e = $state(100)}{#snippet s()}<i>{a} {x} {i} {c} {d} {e}{#if e}{e + d}{/if}</i>{/snippet}<div>{@render s()}</div>{@render s()}<button onclick={() => { e += 1 }}>e</button>{/if}{/each}
<button onclick={() => { a += 1 }}>x</button><button onclick={() => { xs = [3, 2, 1] }}>x</button>
