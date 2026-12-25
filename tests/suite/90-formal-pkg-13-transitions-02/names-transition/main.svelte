<script>
	/** @param {string} label */
	const fn = (label) => (/** @type {Element} */ el, /** @type {any} */ p, /** @type {any} */ o) => {
		console.log(`${el.id.slice(1)}: ${label}(el,${p},${o})`);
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

	let show = $state(false);
</script>

<button onclick={() => (show = !show)}>change</button>

<svelte:boundary onerror={() => console.log('0: error')}>
	{#if show}<p id="e0" transition:t?.my-fn={ev(0)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('1: error')}>
	{#if show}<p id="e1" transition:t.a.b = "{ev(1)}">{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('2: error')}>
	{#if show}<p id="e2" transition:t.f..g={ev(2)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('3: error')}>
	{#if show}<p id="e3" transition:n?.f={ev(3)}>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('4: error')}>
	{#if show}<p id="e4" transition:n.f = "{ev(4)}">{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
<svelte:boundary onerror={() => console.log('5: error')}>
	{#if show}<p id="e5" transition:z?.my-fn>{show}</p>{/if}
	{#snippet failed()}failed{/snippet}
</svelte:boundary>
