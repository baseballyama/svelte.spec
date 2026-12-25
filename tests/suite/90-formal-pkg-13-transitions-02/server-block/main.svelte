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

{#if y}<p in:f={ev(1)} out:f>{y}</p>{:else}<i in:f={ev(1)} out:f></i>{/if}{#key y}<b in:f={ev(1)} out:f>{y}</b>{/key}{#each xs as x (x)}<u in:f={ev(1)} out:f>{x}</u>{/each}
{#if y}<p transition:t.a.b={ev(2)}>{y}</p>{:else}<i transition:t.a.b={ev(2)}></i>{/if}{#key y}<b transition:t.a.b={ev(2)}>{y}</b>{/key}{#each xs as x (x)}<u transition:t.a.b={ev(2)}>{x}</u>{/each}
{#if y}<p transition:n.q|global>{y}</p>{:else}<i transition:n.q|global></i>{/if}{#key y}<b transition:n.q|global>{y}</b>{/key}{#each xs as x (x)}<u transition:n.q|global>{x}</u>{/each}
{#if y}<p out:t?.my-fn|local={ev(3)} in:g={n.q.r}>{y}</p>{:else}<i out:t?.my-fn|local={ev(3)} in:g={n.q.r}></i>{/if}{#key y}<b out:t?.my-fn|local={ev(3)} in:g={n.q.r}>{y}</b>{/key}{#each xs as x (x)}<u out:t?.my-fn|local={ev(3)} in:g={n.q.r}>{x}</u>{/each}
{#each xs as x (x)}<li animate:t.a.b={ev(4)}>{x}</li>{/each}
{#each xs as x (x)}<li animate:n.q>{x}</li>{/each}
