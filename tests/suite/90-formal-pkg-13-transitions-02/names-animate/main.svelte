<script>
	/** @param {string} label */
	const fn = (label) => (/** @type {Element} */ el, /** @type {any} */ p, /** @type {any} */ o) => {
		console.log(`${el.id.slice(1)}: ${label}(el,${o},)`);
		return {};
	};
	/** @param {number} i */
	const ev = (i) => {
		console.log(`${i}: ev ${i}`);
		return i;
	};
	const f = fn('f');
	const n = undefined;
	const z = null;
	const t = { f: fn('t.f'), 'my-fn': fn('t.my-fn'), '1x': fn('t.1x'), 'é': fn('t.é'), 'b?c': fn('t.b?c'), $x_1: fn('t.$x_1'), class: fn('t.class'), a: { b: fn('t.a.b'), 'c-d': { e: fn('t.a.c-d.e') } } };

	let xs = $state([1, 2]);
</script>

<button onclick={() => (xs = [2, 1])}>change</button>

<ul>
	{#each xs as x (x)}<li id="e0" animate:f={ev(0)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e1" animate:t.f = "{ev(1)}">{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e2" animate:t?.f={ev(2)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e3" animate:t.a.b={ev(3)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e4" animate:t.a?.b = "{ev(4)}">{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e5" animate:t?.a?.b={ev(5)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e6" animate:t.my-fn={ev(6)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e7" animate:t?.my-fn = "{ev(7)}">{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e8" animate:t.a.c-d.e={ev(8)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e9" animate:t.a?.c-d?.e={ev(9)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e10" animate:t.1x = "{ev(10)}">{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e11" animate:t.é={ev(11)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e12" animate:t?.é={ev(12)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e13" animate:t.b?c = "{ev(13)}">{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e14" animate:t.$x_1={ev(14)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e15" animate:t.class={ev(15)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e16" animate:t.f..g = "{ev(16)}">{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e17" animate:t.f.={ev(17)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e18" animate:t.a.b?.={ev(18)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e19" animate:t.a.b?..c = "{ev(19)}">{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e20" animate:f|global={ev(20)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e21" animate:f|foo={ev(21)}>{x}</li>{/each}
</ul>
<ul>
	{#each xs as x (x)}<li id="e22" animate:t.my-fn|local = "{ev(22)}">{x}</li>{/each}
</ul>
