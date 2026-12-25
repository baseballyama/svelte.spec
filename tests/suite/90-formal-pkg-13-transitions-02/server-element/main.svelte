<script>
	/** @param {any} x */
	const ev = (x) => console.log(`ev ${x}`);
	const f = () => console.log('f');
	const t = {
		get a() {
			throw new Error('a');
		},
		'my-fn': f
	};
	/** @type {any} */
	const n = undefined;
	/** @type {any} */
	const g = n;
	let y = $state(1);
	let tag = 'div';
	let xs = [1, 2];
</script>

<p id="x" in:f={ev(1)} out:f>{y}</p>
<svelte:element this={tag} in:f={ev(1)} out:f class="c">{y}</svelte:element>
<p id="x" transition:t.a.b={ev(2)}>{y}</p>
<svelte:element this={tag} transition:t.a.b={ev(2)} class="c">{y}</svelte:element>
<p id="x" transition:n.q|global>{y}</p>
<svelte:element this={tag} transition:n.q|global class="c">{y}</svelte:element>
<p id="x" out:t?.my-fn|local={ev(3)} in:g={n.q.r}>{y}</p>
<svelte:element this={tag} out:t?.my-fn|local={ev(3)} in:g={n.q.r} class="c">{y}</svelte:element>
