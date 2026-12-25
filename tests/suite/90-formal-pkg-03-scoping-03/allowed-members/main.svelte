<script>
	import * as i from './x.js';
	const c = $state({});
	function f(a = c) {
		c.b = 1; c.b.c++; c[0] ??= 1; [c.b, ...c.c] = []; ({ x: c.b = 1 } = {}); for (c.b of []); delete c.b;
		i.x.y = 1;
	}
</script>

<button onclick={() => { c.b = 1; c.b.c++; c[0] ??= 1; [c.b, ...c.c] = []; ({ x: c.b = 1 } = {}); for (c.b of []); delete c.b; }}>x</button>
<input bind:value={c.v} /><div bind:this={c.d}></div>
{#each [{}] as e, n}{@const k = {}}<button onclick={() => { e.b = 1; e.b.c++; e[0] ??= 1; [e.b, ...e.c] = []; ({ x: e.b = 1 } = {}); for (e.b of []); delete e.b; n.x = 1; k.x = 1; }}>x</button>
<input bind:value={e.v} />{/each}
{#await {} then t}<button onclick={() => { t.x = 1; }}>x</button>
{:catch r}<button onclick={() => { r.x++; }}>x</button>
{/await}
{#snippet s(p)}<button onclick={() => { p.b = 1; p.b.c++; p[0] ??= 1; [p.b, ...p.c] = []; ({ x: p.b = 1 } = {}); for (p.b of []); delete p.b; }}>x</button>
<input bind:value={p.v} />{/snippet}
